/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import DLMF.OrthogonalPolynomials.General
public import DLMF.OrthogonalPolynomials.JacobiDiscriminant
public import DLMF.OrthogonalPolynomials.Integrals.AngularRepresentations
public import DLMF.OrthogonalPolynomials.Integrals.HermiteNorms
public import DLMF.OrthogonalPolynomials.Basic.General
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Differential.JacobiEquation
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import DLMF.OrthogonalPolynomials.Classical
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Hypergeometric.Basic.RealPochhammer

/-!
# Weight measures and the Laguerre and Hermite instances

The weight measures, the location of the zeros of orthogonal polynomials for a weight measure,
and the Laguerre and Hermite polynomials as instances of the general theory.

## Main definitions

* `weightMeasure`: the measure `w(x) dx` on a set `I`.
* `hermiteMeasure`, `laguerreMeasure`, `laguerreWeight`: the Hermite and Laguerre weights.
* `laguerreRealPolynomial`: the Laguerre polynomials as real polynomials.

## Main results

* `isOrthogonalPolynomials_weightMeasure`: a weight positive on a set of positive measure that
  integrates every polynomial yields an instance as soon as orthogonality is known.
* `IsOrthogonalPolynomials.lt_of_mem_roots`, `IsOrthogonalPolynomials.mem_roots_lt`: the zeros
  lie strictly inside any almost-everywhere bounds of the measure;
  `IsOrthogonalPolynomials.exists_strictMono_roots` lists them increasingly and identifies them
  with all complex zeros.
* `laguerre_isOrthogonalPolynomials`, `hermite_isOrthogonalPolynomials`: the instances.
* `laguerrePolynomialL_zeros_pos`, `hermitePolynomialH_zeros_bound`: the zeros are real, simple
  and in the interval of orthogonality (DLMF §18.16); for Hermite with the bound `|x| < √(2n+1)`
  of DLMF 18.16.16.

## Implementation notes

The Hermite zero bound `|x| < √(2n+1)` comes from a Gershgorin-type argument on the
recurrence.
-/

public section

open MeasureTheory Polynomial Set
open scoped ENNReal NNReal Nat

noncomputable section

namespace DLMF.OrthogonalPolynomials

/-! ### Weight measures -/

/-- The measure `w(x) dx` on `I`. -/
@[expose]
def weightMeasure (I : Set ℝ) (w : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict I).withDensity fun x => ((w x).toNNReal : ℝ≥0∞)

/-- `weightMeasure` unfolds to its defining formula. -/
theorem weightMeasure_def (I : Set ℝ) (w : ℝ → ℝ) :
    weightMeasure I w = (volume.restrict I).withDensity fun x => ((w x).toNNReal : ℝ≥0∞) := rfl

/-- Integration against `weightMeasure I w` is integration of `w g` over `I`. -/
theorem integral_weightMeasure {I : Set ℝ} (hI : MeasurableSet I) {w : ℝ → ℝ}
    (hw : Measurable w) (hwnn : ∀ x ∈ I, 0 ≤ w x) (g : ℝ → ℝ) :
    ∫ x, g x ∂weightMeasure I w = ∫ x in I, w x * g x := by
  rw [weightMeasure, integral_withDensity_eq_integral_smul hw.real_toNNReal]
  refine setIntegral_congr_fun hI fun x hx => ?_
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hwnn x hx)]

/-- `g` is integrable for `weightMeasure I w` iff `w g` is integrable on `I`. -/
theorem integrable_weightMeasure_iff {I : Set ℝ} (hI : MeasurableSet I) {w : ℝ → ℝ}
    (hw : Measurable w) (hwnn : ∀ x ∈ I, 0 ≤ w x) (g : ℝ → ℝ) :
    Integrable g (weightMeasure I w) ↔ IntegrableOn (fun x => w x * g x) I := by
  rw [weightMeasure, integrable_withDensity_iff_integrable_smul hw.real_toNNReal]
  refine integrableOn_congr_fun (fun x hx => ?_) hI
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hwnn x hx)]

/-- `weightMeasure I w` is concentrated on `I`. -/
theorem ae_weightMeasure_mem {I : Set ℝ} (hI : MeasurableSet I) (w : ℝ → ℝ) :
    ∀ᵐ x ∂weightMeasure I w, x ∈ I :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hI)

/-- A nonzero polynomial has positive weighted square integral on a set of positive measure. -/
theorem setIntegral_weight_mul_sq_pos {I : Set ℝ} (hI : MeasurableSet I) (hvol : 0 < volume I)
    {w : ℝ → ℝ} (hwpos : ∀ x ∈ I, 0 < w x) {q : ℝ[X]} (hq : q ≠ 0)
    (hint : IntegrableOn (fun x => w x * q.eval x ^ 2) I) :
    0 < ∫ x in I, w x * q.eval x ^ 2 := by
  have hnn : 0 ≤ᵐ[volume.restrict I] fun x => w x * q.eval x ^ 2 :=
    (ae_restrict_iff' hI).2 (Filter.Eventually.of_forall fun x hx =>
      mul_nonneg (hwpos x hx).le (sq_nonneg _))
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hfin : ((q.roots.toFinset : Finset ℝ) : Set ℝ).Finite := Finset.finite_toSet _
  have hsub : I \ (q.roots.toFinset : Set ℝ) ⊆
      Function.support (fun x => w x * q.eval x ^ 2) ∩ I := by
    rintro x ⟨hxI, hxr⟩
    refine ⟨mul_ne_zero (hwpos x hxI).ne' (pow_ne_zero 2 fun h => hxr ?_), hxI⟩
    simp [Multiset.mem_toFinset, mem_roots hq, h]
  calc (0 : ℝ≥0∞) < volume I := hvol
    _ = volume (I \ (q.roots.toFinset : Set ℝ)) :=
      (measure_sdiff_null (hfin.measure_zero volume)).symm
    _ ≤ _ := measure_mono hsub

/-- The general theory applies to any weight that is positive on a set of positive measure and
integrates every polynomial. -/
theorem isOrthogonalPolynomials_weightMeasure {I : Set ℝ} (hI : MeasurableSet I)
    (hvol : 0 < volume I) {w : ℝ → ℝ} (hw : Measurable w) (hwpos : ∀ x ∈ I, 0 < w x)
    (hint : ∀ q : ℝ[X], IntegrableOn (fun x => q.eval x * w x) I)
    {p : ℕ → ℝ[X]} (hdeg : ∀ n, (p n).natDegree = n) (hne : ∀ n, p n ≠ 0)
    (horth : ∀ m n, m ≠ n → ∫ x in I, (p m).eval x * (p n).eval x * w x = 0) :
    IsOrthogonalPolynomials (weightMeasure I w) p := by
  have hwnn : ∀ x ∈ I, 0 ≤ w x := fun x hx => (hwpos x hx).le
  have hsq (q : ℝ[X]) : IntegrableOn (fun x => w x * q.eval x ^ 2) I :=
    (hint (q * q)).congr_fun (fun x _ => by simp only [eval_mul]; ring) hI
  refine ⟨hdeg, fun n => ?_, fun n => ?_, fun m n hmn => ?_⟩
  · exact (integrable_weightMeasure_iff hI hw hwnn _).2 (hsq (p n))
  · rw [integral_weightMeasure hI hw hwnn]
    exact setIntegral_weight_mul_sq_pos hI hvol hwpos (hne n) (hsq (p n))
  · rw [integral_weightMeasure hI hw hwnn, ← horth m n hmn]
    exact setIntegral_congr_fun hI fun x _ => by ring

/-! ### Zeros lie in the support -/

namespace IsOrthogonalPolynomials

variable {μ : Measure ℝ} {p : ℕ → ℝ[X]} (h : IsOrthogonalPolynomials μ p)

include h

/-- Factoring out a zero of `p n`: the cofactor is nonzero and of degree less than `n`. -/
theorem exists_cofactor {n : ℕ} {x₀ : ℝ} (hx : x₀ ∈ (p n).roots) :
    ∃ q : ℝ[X], q ≠ 0 ∧ q.degree < n ∧ ∀ x, (p n).eval x = (x - x₀) * q.eval x := by
  have hp0 := h.ne_zero n
  have hroot : IsRoot (p n) x₀ := (mem_roots hp0).1 hx
  have hfac : (X - C x₀) * (p n /ₘ (X - C x₀)) = p n := mul_divByMonic_eq_iff_isRoot.2 hroot
  refine ⟨p n /ₘ (X - C x₀), fun h0 => ?_, ?_, fun x => ?_⟩
  · rw [h0, mul_zero] at hfac
    exact hp0 hfac.symm
  · have hlt := degree_divByMonic_lt (p n) (X - C x₀) hp0 (by rw [degree_X_sub_C]; simp)
    rwa [degree_eq_natDegree hp0, h.1 n] at hlt
  · conv_lhs => rw [← hfac]
    simp

/-- If `(x - x₀) q(x)²` integrates to zero against `μ` and `x₀ < x` almost everywhere, then
`q = 0`; the contrapositive drives the support theorems. -/
theorem eq_of_sign {q : ℝ[X]} (hq : q ≠ 0) {N : ℕ} (hd : q.degree < N) {s : ℝ → ℝ}
    (hs : ∀ᵐ x ∂μ, 0 < s x) (hsi : Integrable (fun x => s x * q.eval x ^ 2) μ)
    (h0 : ∫ x, s x * q.eval x ^ 2 ∂μ = 0) : False := by
  have hnn : 0 ≤ᵐ[μ] fun x => s x * q.eval x ^ 2 :=
    hs.mono fun x hx => mul_nonneg hx.le (sq_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hsi).1 h0
  have hq2 : (fun x => q.eval x ^ 2) =ᵐ[μ] 0 := by
    filter_upwards [hz, hs] with x hx hsx
    exact (mul_eq_zero.1 hx).resolve_left hsx.ne'
  have hpos := h.integral_eval_sq_pos hq hd
  rw [integral_congr_ae hq2] at hpos
  simp at hpos

/-- Every zero of `p n` lies to the right of an almost-everywhere lower bound of `μ`. -/
theorem lt_of_mem_roots {a : ℝ} (ha : ∀ᵐ x ∂μ, a < x) {n : ℕ} {x₀ : ℝ}
    (hx : x₀ ∈ (p n).roots) : a < x₀ := by
  by_contra hle
  push Not at hle
  obtain ⟨q, hq, hd, hev⟩ := h.exists_cofactor hx
  have hint : ∫ x, q.eval x * (p n).eval x ∂μ = 0 := h.integral_mul_eq_zero_of_degree_lt hd
  refine h.eq_of_sign hq hd (s := fun x => x - x₀) (ha.mono fun x hx => by linarith)
    ((h.integrable_mul q (p n)).congr (Filter.Eventually.of_forall fun x => ?_)) ?_
  · simp only [hev]; ring
  · rw [← hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [hev]; ring)

/-- Every zero of `p n` lies to the left of an almost-everywhere upper bound of `μ`. -/
theorem mem_roots_lt {b : ℝ} (hb : ∀ᵐ x ∂μ, x < b) {n : ℕ} {x₀ : ℝ}
    (hx : x₀ ∈ (p n).roots) : x₀ < b := by
  by_contra hle
  push Not at hle
  obtain ⟨q, hq, hd, hev⟩ := h.exists_cofactor hx
  have hint : ∫ x, q.eval x * (p n).eval x ∂μ = 0 := h.integral_mul_eq_zero_of_degree_lt hd
  refine h.eq_of_sign hq hd (s := fun x => x₀ - x) (hb.mono fun x hx => by linarith)
    ((h.integrable_mul q (p n)).neg.congr (Filter.Eventually.of_forall fun x => ?_)) ?_
  · simp only [hev, Pi.neg_apply]; ring
  · rw [show (0 : ℝ) = -0 by simp, ← hint, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [hev]; ring)

/-- The zeros of `p n`, listed increasingly; they are all the complex zeros. -/
theorem exists_strictMono_roots (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, x i ∈ (p n).roots) ∧
      ∀ z : ℂ, ((p n).map (algebraMap ℝ ℂ)).eval z = 0 ↔ ∃ i, z = (x i : ℂ) := by
  classical
  obtain ⟨hcard, hnodup⟩ := orthogonal_polynomials_roots h n
  have hs : (p n).roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
  let x := (p n).roots.toFinset.orderEmbOfFin hs
  have hmem (i : Fin n) : x i ∈ (p n).roots :=
    Multiset.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ hs i)
  refine ⟨x, x.strictMono, hmem, fun z => ?_⟩
  have hp0 := h.ne_zero n
  have hmap0 : (p n).map (algebraMap ℝ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 hp0
  have hroots := roots_map_of_injective_of_card_eq_natDegree (algebraMap ℝ ℂ).injective
    (hcard.trans (h.1 n).symm)
  rw [← IsRoot.def, ← mem_roots hmap0, ← hroots, Multiset.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hrs : r ∈ ((p n).roots.toFinset : Set ℝ) := Multiset.mem_toFinset.2 hr
    rw [← Finset.range_orderEmbOfFin _ hs] at hrs
    obtain ⟨i, rfl⟩ := Set.mem_range.1 hrs
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨x i, hmem i, rfl⟩

end IsOrthogonalPolynomials

/-! ### Hermite polynomials -/

/-- The Hermite weight `e^{-x²}` on `ℝ`. -/
@[expose]
def hermiteMeasure : Measure ℝ := weightMeasure univ fun x => Real.exp (-(x ^ 2))

/-- `hermiteMeasure` unfolds to its defining formula. -/
theorem hermiteMeasure_def :
    hermiteMeasure = weightMeasure univ fun x => Real.exp (-(x ^ 2)) := rfl

/-- The real Hermite polynomial `H_n` has degree `n`. -/
theorem hermiteRealPolynomial_natDegree (n : ℕ) : (hermiteRealPolynomial n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (hermiteRealPolynomial_natDegree_coeff n).1
    (by rw [(hermiteRealPolynomial_natDegree_coeff n).2]; positivity)

/-- The real Hermite polynomial `H_n` is nonzero. -/
theorem hermiteRealPolynomial_ne_zero (n : ℕ) : hermiteRealPolynomial n ≠ 0 := fun h0 => by
  have := (hermiteRealPolynomial_natDegree_coeff n).2
  rw [h0, coeff_zero] at this
  exact (pow_ne_zero n two_ne_zero) this.symm

/-- The Hermite polynomials are orthogonal for `e^{-x²} dx`. -/
theorem hermite_isOrthogonalPolynomials : IsOrthogonalPolynomials hermiteMeasure
    hermiteRealPolynomial := by
  refine isOrthogonalPolynomials_weightMeasure MeasurableSet.univ (by simp) (by fun_prop)
    (fun x _ => Real.exp_pos _)
    (fun q => (TauCeti.integrable_eval_mul_exp_neg_sq q).integrableOn)
    hermiteRealPolynomial_natDegree hermiteRealPolynomial_ne_zero fun m n hmn => ?_
  rw [setIntegral_univ]
  have := hermitePolynomialH_orthogonality m n
  simp only [aeval_hermitePolynomialH_eq_eval, hmn, ite_false] at this
  exact this

/-- Evaluating the integer Hermite polynomial at `z ∈ ℂ` agrees with evaluating its real form. -/
theorem aeval_hermitePolynomialH_complex (n : ℕ) (z : ℂ) :
    (aeval z (hermitePolynomialH n) : ℂ) =
        ((hermiteRealPolynomial n).map (algebraMap ℝ ℂ)).eval z := by
  rw [aeval_def, eval₂_eq_eval_map, hermiteRealPolynomial, Polynomial.map_map]
  congr 2

/-- The zeros of `H_n` are real and simple: the qualitative part of DLMF 18.16.16. -/
theorem hermitePolynomialH_zeros_real (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧
      ∀ z : ℂ, (aeval z (hermitePolynomialH n) : ℂ) = 0 ↔ ∃ i, z = (x i : ℂ) := by
  obtain ⟨x, hx, -, hz⟩ := hermite_isOrthogonalPolynomials.exists_strictMono_roots n
  exact ⟨x, hx, fun z => by rw [aeval_hermitePolynomialH_complex]; exact hz z⟩

/-! #### The bound `|x| < √(2n+1)` for the zeros of `H_n`

With `c = √(2n+1)` and `u_k = H_k(ξ)/c^k`, the recurrence reads
`ξ u_k = (c/2) u_{k+1} + (k/c) u_{k-1}`. At an index where `|u_k|` is maximal over `k < n`
(using `u_n = 0` at a zero `ξ` of `H_n`), this gives `|ξ| ≤ c/2 + (n-1)/c < c`. -/

/-- The Hermite recurrence `H_{k+2}(ξ) = 2ξ H_{k+1}(ξ) - 2(k+1) H_k(ξ)`. -/
theorem eval_hermiteRealPolynomial_succ_succ (k : ℕ) (ξ : ℝ) :
    (hermiteRealPolynomial (k + 2)).eval ξ =
      2 * ξ * (hermiteRealPolynomial (k + 1)).eval ξ - 2 * (k + 1) *
          (hermiteRealPolynomial k).eval ξ := by
  simp only [hermiteRealPolynomial, hermitePolynomialH_recurrence, Polynomial.map_sub,
      Polynomial.map_mul,
    map_X, eval_sub, eval_mul, eval_X, eq_intCast]
  push_cast
  simp

/-- `H_1(ξ) = 2ξ`. -/
theorem eval_hermiteRealPolynomial_one (ξ : ℝ) : (hermiteRealPolynomial 1).eval ξ = 2 * ξ := by
  simp [hermiteRealPolynomial]

/-- Every zero of `H_n` satisfies `|ξ| < √(2n+1)` (DLMF 18.16.16). -/
theorem abs_lt_sqrt_of_hermiteRealPolynomial_eval_eq_zero {n : ℕ} {ξ : ℝ}
    (hroot : (hermiteRealPolynomial n).eval ξ = 0) : |ξ| < Real.sqrt (2 * n + 1) := by
  set c := Real.sqrt (2 * n + 1) with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 = 2 * n + 1 := Real.sq_sqrt (by positivity)
  have hn : n ≠ 0 := by
    rintro rfl
    simp [hermiteRealPolynomial] at hroot
  set H : ℕ → ℝ := fun k => (hermiteRealPolynomial k).eval ξ with hH
  set u : ℕ → ℝ := fun k => H k / c ^ k with hu
  have hrec (k : ℕ) (hk : 1 ≤ k) :
      ξ * u k = c / 2 * u (k + 1) + k / c * u (k - 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h2 := eval_hermiteRealPolynomial_succ_succ j ξ
    simp only [hu, hH, show 1 + j = j + 1 by omega, Nat.add_sub_cancel]
    rw [h2]
    field_simp
    push_cast
    ring
  have hrec0 : ξ * u 0 = c / 2 * u 1 := by
    simp only [hu, hH, eval_hermiteRealPolynomial_one, pow_zero, pow_one]
    simp [hermiteRealPolynomial]
    field_simp
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range n) (fun k => |u k|)
    ⟨0, Finset.mem_range.2 (Nat.pos_of_ne_zero hn)⟩
  have hk₀n : k₀ < n := Finset.mem_range.1 hk₀
  set M := |u k₀|
  have hu0 : u 0 = 1 := by simp [hu, hH, hermiteRealPolynomial]
  have hM : 0 < M := lt_of_lt_of_le (by rw [hu0]; norm_num)
    (hmax 0 (Finset.mem_range.2 (Nat.pos_of_ne_zero hn)))
  have hup : |u (k₀ + 1)| ≤ M := by
    rcases Nat.lt_or_ge (k₀ + 1) n with h | h
    · exact hmax _ (Finset.mem_range.2 h)
    · have : k₀ + 1 = n := by omega
      rw [this]
      simp only [hu, hH, hroot, zero_div, abs_zero]
      exact hM.le
  have hdown : |u (k₀ - 1)| ≤ M := hmax _ (Finset.mem_range.2 (by omega))
  have hbound : |ξ| * M ≤ (c / 2 + (n - 1) / c) * M := by
    have hk₀le : (k₀ : ℝ) ≤ n - 1 := by
      have : (k₀ : ℝ) + 1 ≤ n := by exact_mod_cast hk₀n
      linarith
    rcases Nat.eq_zero_or_pos k₀ with h0 | hpos
    · have hk : k₀ = 0 := h0
      have h1 : |ξ| * M = c / 2 * |u 1| := by
        simp only [M, hk]
        rw [← abs_mul, hrec0, abs_mul, abs_of_pos (half_pos hc)]
      rw [h1]
      have hnn : 0 ≤ (n - 1 : ℝ) / c * M := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
        exact mul_nonneg (div_nonneg (by linarith) hc.le) hM.le
      have := mul_le_mul_of_nonneg_left (show |u 1| ≤ M by simpa [hk] using hup)
        (half_pos hc).le
      nlinarith
    · have h1 : |ξ| * M ≤ c / 2 * |u (k₀ + 1)| + k₀ / c * |u (k₀ - 1)| := by
        rw [show |ξ| * M = |ξ * u k₀| from (abs_mul _ _).symm, hrec k₀ hpos]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos (half_pos hc),
          abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hc.le)]
      calc |ξ| * M ≤ c / 2 * |u (k₀ + 1)| + k₀ / c * |u (k₀ - 1)| := h1
        _ ≤ c / 2 * M + (n - 1) / c * M := by
          have h2 := mul_le_mul_of_nonneg_left hup (half_pos hc).le
          have h3 : (k₀ : ℝ) / c * |u (k₀ - 1)| ≤ (n - 1) / c * M :=
            mul_le_mul (div_le_div_of_nonneg_right hk₀le hc.le) hdown (abs_nonneg _)
              (div_nonneg (by linarith [(Nat.cast_nonneg k₀ : (0 : ℝ) ≤ k₀)]) hc.le)
          linarith
        _ = (c / 2 + (n - 1) / c) * M := by ring
  have hξ : |ξ| ≤ c / 2 + (n - 1) / c := le_of_mul_le_mul_right hbound hM
  have hlt : c / 2 + (n - 1) / c < c := by
    rw [div_add_div _ _ (two_ne_zero) hc.ne', div_lt_iff₀ (by positivity)]
    nlinarith
  exact hξ.trans_lt hlt

/-- The zeros of `H_n` are real, simple, and satisfy `|x| < √(2n+1)` (DLMF 18.16.16). -/
theorem hermitePolynomialH_zeros_bound (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, |x i| < Real.sqrt (2 * n + 1)) ∧
      ∀ z : ℂ, (aeval z (hermitePolynomialH n) : ℂ) = 0 ↔ ∃ i, z = (x i : ℂ) := by
  obtain ⟨x, hx, hmem, hz⟩ := hermite_isOrthogonalPolynomials.exists_strictMono_roots n
  refine ⟨x, hx, fun i => abs_lt_sqrt_of_hermiteRealPolynomial_eval_eq_zero ?_, fun z => ?_⟩
  · exact (mem_roots (hermiteRealPolynomial_ne_zero n)).1 (hmem i)
  · rw [aeval_hermitePolynomialH_complex]
    exact hz z

/-! ### Real forms of complex-defined polynomials -/

open DLMF.Hypergeometric DLMF.Confluent in
/-- At a real argument the Pochhammer symbol `(x)_k` is the real rising factorial. This is
`DLMF.Hypergeometric.pochhammer_ofReal`. -/
theorem pochhammer_ofReal_eq_eval (x : ℝ) (k : ℕ) : pochhammer (x : ℂ) k =
    ((ascPochhammer ℝ k).eval x : ℝ) :=
  pochhammer_ofReal x k

/-- Evaluating the complexification of a real polynomial at a real point gives the real value. -/
theorem eval_map_ofReal (q : ℝ[X]) (x : ℝ) :
    (q.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((q.eval x : ℝ) : ℂ) := by
  rw [eval_map]
  exact eval₂_at_apply (algebraMap ℝ ℂ) x

/-! ### Laguerre polynomials -/

/-- The real coefficients of `L_n^{(α)}` in powers of `x`. -/
@[expose]
def laguerreCoeffR (α : ℝ) (n j : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval (α + 1) / n ! *
    ((ascPochhammer ℝ j).eval (-(n : ℝ)) / ((ascPochhammer ℝ j).eval (α + 1) * j !))

/-- `laguerreCoeffR` unfolds to its defining formula. -/
theorem laguerreCoeffR_def (α : ℝ) (n j : ℕ) :
    laguerreCoeffR α n j =
      (ascPochhammer ℝ n).eval (α + 1) / n ! *
          ((ascPochhammer ℝ j).eval (-(n : ℝ)) / ((ascPochhammer ℝ j).eval (α + 1) * j !)) := rfl

/-- `L_n^{(α)}` as a real polynomial. -/
@[expose]
def laguerreRealPolynomial (α : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (laguerreCoeffR α n j) * X ^ j

/-- `laguerreRealPolynomial` unfolds to its defining formula. -/
theorem laguerreRealPolynomial_def (α : ℝ) (n : ℕ) :
    laguerreRealPolynomial α n = ∑ j ∈ Finset.range (n + 1), C (laguerreCoeffR α n j) * X ^ j := rfl

open DLMF.Hypergeometric DLMF.Confluent in
/-- The real Laguerre coefficients, cast to `ℂ`, are the coefficients of the complex Laguerre
polynomial. -/
theorem laguerreCoeffR_ofReal (α : ℝ) (n j : ℕ) :
    ((laguerreCoeffR α n j : ℝ) : ℂ) =
      pochhammer ((α : ℂ) + 1) n / n ! * kummerMCoeff (-(n : ℂ)) ((α : ℂ) + 1) j := by
  rw [show (α : ℂ) + 1 = ((α + 1 : ℝ) : ℂ) by push_cast; ring,
    show -(n : ℂ) = ((-(n : ℝ) : ℝ) : ℂ) by push_cast; ring, kummerMCoeff,
                                              pochhammer_ofReal_eq_eval,
    pochhammer_ofReal_eq_eval, pochhammer_ofReal_eq_eval, laguerreCoeffR]
  push_cast
  ring

/-- The complexified real Laguerre polynomial evaluates to `L_n^{(α)}(z)`. -/
theorem eval_map_laguerreRealPolynomial (α : ℝ) (n : ℕ) (z : ℂ) :
    ((laguerreRealPolynomial α n).map (algebraMap ℝ ℂ)).eval z = laguerrePolynomialL α n z := by
  rw [laguerrePolynomialL_eq_sum_coeff, laguerreRealPolynomial, Polynomial.map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, eval_mul, eval_C, eval_pow,
    eval_X]
  rw [show algebraMap ℝ ℂ (laguerreCoeffR α n j) = ((laguerreCoeffR α n j : ℝ) : ℂ) from rfl,
    laguerreCoeffR_ofReal]

/-- At a real point the real Laguerre polynomial agrees with `L_n^{(α)}`. -/
theorem eval_laguerreRealPolynomial (α : ℝ) (n : ℕ) (x : ℝ) :
    (((laguerreRealPolynomial α n).eval x : ℝ) : ℂ) = laguerrePolynomialL α n x := by
  rw [← eval_map_ofReal, eval_map_laguerreRealPolynomial]

/-- For `α > -1` the leading Laguerre coefficient is nonzero. -/
theorem laguerreCoeffR_self_ne_zero {α : ℝ} (hα : -1 < α) (n : ℕ) : laguerreCoeffR α n n ≠ 0 := by
  have hp : 0 < (ascPochhammer ℝ n).eval (α + 1) := ascPochhammer_pos n _ (by linarith)
  have hneg : (ascPochhammer ℝ n).eval (-(n : ℝ)) ≠ 0 := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_self]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast n.factorial_ne_zero)
  unfold laguerreCoeffR
  have hf : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  exact mul_ne_zero (div_ne_zero hp.ne' hf) (div_ne_zero hneg (mul_ne_zero hp.ne' hf))

/-- The coefficients of the real Laguerre polynomial. -/
theorem laguerreRealPolynomial_coeff (α : ℝ) (n k : ℕ) :
    (laguerreRealPolynomial α n).coeff k = if k < n + 1 then laguerreCoeffR α n k else 0 := by
  simp only [laguerreRealPolynomial, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

/-- For `α > -1` the real Laguerre polynomial `L_n^{(α)}` has degree `n`. -/
theorem laguerreRealPolynomial_natDegree {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (laguerreRealPolynomial α n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
    rw [laguerreRealPolynomial_coeff]
    simp [show ¬ k < n + 1 by omega]
  · rw [laguerreRealPolynomial_coeff]
    simpa using laguerreCoeffR_self_ne_zero hα n

/-- For `α > -1` the real Laguerre polynomial is nonzero. -/
theorem laguerreRealPolynomial_ne_zero {α : ℝ} (hα : -1 <
    α) (n : ℕ) : laguerreRealPolynomial α n ≠ 0 :=
  fun h0 => laguerreCoeffR_self_ne_zero hα n (by
    have := laguerreRealPolynomial_coeff α n n
    simp only [h0, coeff_zero, show n < n + 1 by omega, ite_true] at this
    exact this.symm)

/-- The Laguerre weight `x^α e^{-x}`. -/
@[expose]
def laguerreWeight (α : ℝ) (x : ℝ) : ℝ := x ^ α * Real.exp (-x)

/-- `laguerreWeight` unfolds to its defining formula. -/
theorem laguerreWeight_def (α : ℝ) (x : ℝ) :
    laguerreWeight α x = x ^ α * Real.exp (-x) := rfl

/-- The Laguerre measure `x^α e^{-x} dx` on `(0,∞)`. -/
@[expose]
def laguerreMeasure (α : ℝ) : Measure ℝ := weightMeasure (Ioi 0) (laguerreWeight α)

/-- `laguerreMeasure` unfolds to its defining formula. -/
theorem laguerreMeasure_def (α : ℝ) :
    laguerreMeasure α = weightMeasure (Ioi 0) (laguerreWeight α) := rfl

/-- For `α > -1`, every polynomial times the Laguerre weight is integrable on `(0, ∞)`. -/
theorem integrableOn_eval_mul_laguerreWeight {α : ℝ} (hα : -1 < α) (q : ℝ[X]) :
    IntegrableOn (fun x => q.eval x * laguerreWeight α x) (Ioi 0) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    refine IntegrableOn.congr_fun (hp.add hq) (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, eval_add]
    ring
  | monomial k c =>
    have hG := Real.GammaIntegral_convergent (s := k + α + 1)
      (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
    refine IntegrableOn.congr_fun (hG.const_mul c) (fun x hx => ?_) measurableSet_Ioi
    simp only [eval_monomial, laguerreWeight]
    rw [show (k : ℝ) + α + 1 - 1 = k + α by ring, Real.rpow_add hx, Real.rpow_natCast]
    ring

/-- The Laguerre polynomials are orthogonal for `x^α e^{-x} dx`. -/
theorem laguerre_isOrthogonalPolynomials {α : ℝ} (hα : -1 < α) :
    IsOrthogonalPolynomials (laguerreMeasure α) (laguerreRealPolynomial α) := by
  refine isOrthogonalPolynomials_weightMeasure measurableSet_Ioi (by simp)
    (by fun_prop)
    (fun x hx => mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _))
    (integrableOn_eval_mul_laguerreWeight hα) (laguerreRealPolynomial_natDegree hα)
    (laguerreRealPolynomial_ne_zero hα) fun m n hmn => ?_
  have horth := laguerrePolynomialL_orthogonal (α := α) hα hmn
  have hc : (∫ x in Ioi (0 : ℝ),
      (((laguerreRealPolynomial α m).eval x * (laguerreRealPolynomial α n).eval x *
      laguerreWeight α x : ℝ) : ℂ)) = 0 := by
    rw [← horth]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [laguerreWeight]
    push_cast
    rw [eval_laguerreRealPolynomial, eval_laguerreRealPolynomial, Complex.ofReal_cpow (le_of_lt hx)]
    ring
  rw [integral_complex_ofReal] at hc
  exact_mod_cast hc

/-- The zeros of `L_n^{(α)}` are real, simple and positive (DLMF §18.16(iv)). -/
theorem laguerrePolynomialL_zeros_pos {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ (∀ i, 0 < x i) ∧
      ∀ z : ℂ, laguerrePolynomialL α n z = 0 ↔ ∃ i, z = (x i : ℂ) := by
  have h := laguerre_isOrthogonalPolynomials hα
  obtain ⟨x, hx, hmem, hz⟩ := h.exists_strictMono_roots n
  refine ⟨x, hx, fun i => h.lt_of_mem_roots ?_ (hmem i), fun z => ?_⟩
  · exact (ae_weightMeasure_mem measurableSet_Ioi _).mono fun x hx => hx
  · rw [← hz z, eval_map_laguerreRealPolynomial]

end DLMF.OrthogonalPolynomials
