/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import Carlson.Elliptic.QuarticIntegral
import DLMF.EllipticIntegrals.Symmetric
public import DLMF.EllipticIntegrals.Reduction
import DLMF.EllipticIntegrals.Basic.SymmetricProperties
public import DLMF.EllipticIntegrals.SymmetricReductionIdentities

/-!
# Reduction of general elliptic integrals (DLMF §19.29)

DLMF §19.29 reduces integrals over a real interval `(y, x)` whose integrands contain the square
root of a quartic or cubic polynomial, written as a product of linear factors
`a_α + b_α t`, to the symmetric integrals `R_F`, `R_D`, `R_J`, `R_C` of
`DLMF.EllipticIntegrals.Symmetric`. This file proves the reductions of §19.29(ii)–(iii); the
notation and algebraic identities of §19.29(i) and the reduction theorems 19.29.4–19.29.10 live
in `DLMF.EllipticIntegrals.SymmetricReductionIdentities`.

## Main definitions

* `reductionIntegral`, `unitVector`, `basicIndices`, `cubicProduct`: the integrals `I(𝐦)`, unit
  vectors, basic integrals and the cubic `s(t)` of §19.29(ii) (DLMF 19.29.11–19.29.14, 19.29.17).
* `quadraticS`, `quadraticD`, `quadraticRF`, `biquadraticU`: the notation of
  DLMF 19.29.24, 19.29.25 and 19.29.31.

## Main results

* `reductionIntegral_reduction`, `reductionIntegral_partial_fraction`,
  `reductionIntegral_cubic_recurrence`, `reductionIntegral_recurrence`: the reduction of `I(𝐦)` to
  basic integrals (DLMF 19.29.ii.p3, 19.29.15, 19.29.16, 19.29.18).
* `SymmetricReduction.quadratic_first`, `SymmetricReduction.quadratic_first_of_pos`,
  `SymmetricReduction.quadratic_second`, `SymmetricReduction.quadratic_third`,
  `SymmetricReduction.quadratic_degenerate`, `SymmetricReduction.quadratic_infinite`: DLMF
  19.29.19–19.29.23.
* `SymmetricReduction.two_quadratics`, `quadraticS_linear_mul`,
  `SymmetricReduction.linear_linear_quadratic`, `SymmetricReduction.linear_quadratic`: DLMF
  19.29.24–19.29.27.
* `SymmetricReduction.cube_difference`, `SymmetricReduction.biquadratic`,
  `SymmetricReduction.quartic_plus`: DLMF 19.29.28–19.29.33.

## Implementation notes

* The case `0 < y` of (19.29.19)
  comes from Carlson's Exercise 9.8-3
  (`Carlson.integral_quadratic_mul_quadratic`). The relations (19.29.15) and (19.29.18) carry
  explicit integrability hypotheses that DLMF leaves implicit.
* **Convergence.** In §19.29(iii) DLMF assumes only that the quadratics are positive on the
  open interval; an integrand can then still be non-integrable (a double zero at an endpoint,
  e.g. `Q₁ = Q₂ = 1 - t²` on `(0, 1)`, or `t⁴` at `y = 0`). The theorems (19.29.19)–(19.29.21),
  (19.29.24), (19.29.26), (19.29.27), (19.29.30) therefore carry an explicit integrability
  hypothesis (`IntegrableOn … (Ioo y x)`), which is DLMF's implicit convergence assumption.
* The coefficients `a_α`, `b_α` are complex, indexed by `Fin 5` (DLMF's `α = 1, …, 5` is
  Lean's `0, …, 4`; the fifth factor occurs only in (19.29.8), (19.29.9)). Square roots are
  principal. All integrals over `(y, x)` with `y < x` are Lebesgue integrals over `Ioo y x`;
  for a non-integrable integrand the Lean value is `0`, so integrability is either implied by
  the hypotheses or assumed explicitly. DLMF's condition that the segment with endpoints
  `a_α + b_α y`, `a_α + b_α x` lie in `ℂ \ (-∞, 0)` is
  `∀ t ∈ [y, x], IsCarlsonArgument (a_α + b_α t)`.

## References

* NIST DLMF §19.29.
* B. C. Carlson, *Toward symbolic integration of elliptic integrals*, J. Symbolic Comput. 28
  (1999).
* B. C. Carlson, *Special Functions of Applied Mathematics*, 1977, §9.8 (formalized in
  `lean-codes`, reused here).

The notation of §19.29 and the reduction helpers live in the namespace
`DLMF.EllipticIntegrals.SymmetricReduction`, which this file opens.
-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace DLMF.EllipticIntegrals

namespace SymmetricReduction
end SymmetricReduction

open SymmetricReduction

/-! ### §19.29(i) Notation -/

/-! ### §19.29(ii) Reduction to basic integrals -/

/-- The integrand of (19.29.11):
`∏_{α=1}^{h} (a_α + b_α t)^{-1/2} ∏_{j=1}^{n} (a_j + b_j t)^{m_j}` (the first `h` of the `n`
linear factors carry the square roots; Lean indices `0, …, n-1`). -/
@[expose]
def SymmetricReduction.reductionIntegrand (h : ℕ) {n : ℕ} (a b : Fin n → ℂ)
    (m : Fin n → ℤ) (t : ℝ) : ℂ :=
  (∏ α ∈ Finset.univ.filter (fun α : Fin n => (α : ℕ) < h), (a α + b α * t) ^ (-1 / 2 : ℂ)) *
    ∏ j, (a j + b j * t) ^ (m j)

/-- DLMF 19.29.11: `I(𝐦) = ∫_y^x ∏_{α=1}^{h} (a_α + b_α t)^{-1/2} ∏_{j=1}^{n} (a_j + b_j t)^{m_j}
dt`, `x > y`, `h = 3` or `4`, `n ≥ h`, integer `m_j` (DLMF's rewriting of (19.2.3)). -/
@[expose,
  dlmf 19.29.E11]
def SymmetricReduction.reductionIntegral (h : ℕ) {n : ℕ} (a b : Fin n → ℂ) (x y : ℝ)
    (m : Fin n → ℤ) : ℂ :=
  ∫ t in Ioo y x, reductionIntegrand h a b m t

/-- DLMF 19.29.12: the unit vector `𝐞_j` (`1` in the `j`th position, `0` elsewhere). -/
@[expose,
  dlmf 19.29.E12]
def SymmetricReduction.unitVector {n : ℕ} (j : Fin n) : Fin n → ℤ := Pi.single j 1

/-- DLMF 19.29.12: `𝐦 = (m_1, …, m_n) = ∑_j m_j 𝐞_j`. -/
@[dlmf 19.29.E12]
theorem SymmetricReduction.eq_sum_smul_unitVector {n : ℕ} (m : Fin n → ℤ) : m = ∑ j, m j •
    unitVector j := by
  funext k
  simp [unitVector, Finset.sum_apply, Pi.single_apply]

/-- DLMF 19.29.13, 19.29.14: the index vectors of the basic integrals: `I(𝟎)`, `I(-𝐞_j)`
(`1 ≤ j ≤ n`) and, in the quartic case `h = 4`, also `I(𝐞_α)` (`1 ≤ α ≤ 4`). The integrals of
(19.29.4), (19.29.7), (19.29.8) are `I(𝟎)`, `I(𝐞_α - 𝐞_δ)`, `I(𝐞_α - 𝐞_5)` (19.29.ii.p1). -/
@[expose,
  dlmf 19.29.E13, dlmf 19.29.E14]
def SymmetricReduction.basicIndices (h n : ℕ) : Set (Fin n → ℤ) :=
  {0} ∪ Set.range (fun j : Fin n => -unitVector j) ∪
    (if h = 4 then {m | ∃ α : Fin n, (α : ℕ) < 4 ∧ m = unitVector α} else ∅)

/-- DLMF 19.29.ii.p3: `I(𝐦)` is a linear combination of basic integrals (19.29.13), (19.29.14)
and algebraic functions; the algebraic part is `[A(t)]_y^x` with `A(t) = s_h(t) P(t)/Q(t)`,
`s_h(t) = ∏_{α ≤ h} √(a_α + b_α t)` and polynomials `P`, `Q`, `Q` nonvanishing on `[y, x]`.
Stated with all `d_{jl} ≠ 0` (19.29.2), the radicands in `ℂ \ (-∞, 0]` and all factors nonzero
on `[y, x]` (so that every `I(𝐦)` is a proper integral). -/
@[dlmf 19.29.ii]
theorem SymmetricReduction.reductionIntegral_reduction {h n : ℕ} (hh : h = 3 ∨ h = 4) (hn : h ≤ n)
    {a b : Fin n → ℂ}
    {x y : ℝ} (hxy : y < x) (hd : ∀ j l : Fin n, j ≠ l → factorDet a b j l ≠ 0)
    (hslit : ∀ α : Fin n, (α : ℕ) < h → ∀ t ∈ Icc y x, a α + b α * t ∈ slitPlane)
    (hnz : ∀ j : Fin n, ∀ t ∈ Icc y x, a j + b j * t ≠ 0) (m : Fin n → ℤ) :
    ∃ (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (P Q : Polynomial ℂ),
      (↑S ⊆ basicIndices h n) ∧ (∀ t ∈ Icc y x, Q.eval (t : ℂ) ≠ 0) ∧
      reductionIntegral h a b x y m = ∑ k ∈ S, c k * reductionIntegral h a b x y k +
        ((∏ α ∈ Finset.univ.filter (fun α : Fin n => (α : ℕ) < h),
            (a α + b α * x) ^ (1 / 2 : ℂ)) * P.eval (x : ℂ) / Q.eval (x : ℂ) -
          (∏ α ∈ Finset.univ.filter (fun α : Fin n => (α : ℕ) < h),
            (a α + b α * y) ^ (1 / 2 : ℂ)) * P.eval (y : ℂ) / Q.eval (y : ℂ)) := by
  sorry

/-- A monomial with the exponent vector `q eⱼ` is `fⱼ^q`. -/
private lemma prod_pow_single {n : ℕ} (f : Fin n → ℂ) (j : Fin n) (q : ℤ) :
    ∏ k, f k ^ ((Pi.single j q : Fin n → ℤ) k) = f j ^ q := by
  rw [Finset.prod_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
  simp

/-- For `l ≠ j`, the monomial with exponent vector `eₗ - eⱼ` is `fₗ / fⱼ`. -/
private lemma prod_pow_unitVector_sub {n : ℕ} (f : Fin n → ℂ) {l j : Fin n} (hlj : l ≠ j) :
    ∏ k, f k ^ ((unitVector l - unitVector j) k) = f l * (f j)⁻¹ := by
  rw [← Finset.prod_subset (Finset.subset_univ {l, j}) (fun k _ hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [unitVector, hk.1, hk.2]), Finset.prod_pair hlj]
  simp [unitVector, hlj, hlj.symm]

/-- DLMF 19.29.15 (Carlson 1999, (2.19)): `b_j I(𝐞_l - 𝐞_j) = d_{lj} I(-𝐞_j) + b_l I(𝟎)`.
DLMF leaves convergence implicit; here `I(-𝐞_j)` and `I(𝟎)` are assumed integrable
and `a_j + b_j t ≠ 0` on `(y, x)` (no other hypothesis, so also for `h` and `n` arbitrary). -/
@[dlmf 19.29.E15]
theorem SymmetricReduction.reductionIntegral_partial_fraction {h n : ℕ} (a b : Fin n → ℂ)
    {x y : ℝ} (j l : Fin n)
    (hj : ∀ t ∈ Ioo y x, a j + b j * t ≠ 0)
    (hi1 : IntegrableOn (reductionIntegrand h a b (-unitVector j)) (Ioo y x))
    (hi0 : IntegrableOn (reductionIntegrand h a b 0) (Ioo y x)) :
    b j * reductionIntegral h a b x y (unitVector l - unitVector j) =
      factorDet a b l j * reductionIntegral h a b x y (-unitVector j) + b l *
          reductionIntegral h a b x y 0 := by
  simp only [reductionIntegral]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi1.const_mul _) (hi0.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hf := hj t ht
  simp only [reductionIntegrand]
  have h0 : ∏ k, (a k + b k * t) ^ ((0 : Fin n → ℤ) k) = 1 := by simp
  have h1 : ∏ k, (a k + b k * t) ^ ((-unitVector j) k) = (a j + b j * t)⁻¹ := by
    rw [show (-unitVector j : Fin n → ℤ) = Pi.single j (-1) by
      funext k; simp [unitVector, Pi.single_apply]; split_ifs <;> simp]
    rw [prod_pow_single (fun k => a k + b k * t), zpow_neg_one]
  rw [h0, h1]
  by_cases hlj : l = j
  · subst hlj
    simp [factorDet]
  · rw [prod_pow_unitVector_sub (fun k => a k + b k * t) hlj]
    set P := ∏ α ∈ Finset.univ.filter (fun α : Fin n => (α : ℕ) < h), (a α + b α * t) ^ (-1 / 2 : ℂ)
    have key : b j * (a l + b l * t) = factorDet a b l j + b l * (a j + b j * t) := by
      simp only [factorDet]; ring
    have hinv : (a j + b j * t) * (a j + b j * t)⁻¹ = 1 := mul_inv_cancel₀ hf
    linear_combination (P * (a j + b j * t)⁻¹) * key + (b l * P) * hinv

/-- DLMF 19.29.18 (Carlson 1999, (3.11)):
`b_j^q I(q 𝐞_l) = ∑_{r=0}^{q} \binom{q}{r} b_l^r d_{lj}^{q-r} I(r 𝐞_j)` for `q = 0, 1, 2, …`,
assuming each `I(r 𝐞_j)`, `0 ≤ r ≤ q`, integrable (convergence is implicit in
DLMF); no other hypothesis. -/
@[dlmf 19.29.E18]
theorem SymmetricReduction.reductionIntegral_recurrence {h n : ℕ} (a b : Fin n → ℂ) {x y : ℝ}
    (j l : Fin n) (q : ℕ)
    (hi : ∀ r ∈ Finset.range (q + 1),
      IntegrableOn (reductionIntegrand h a b ((r : ℤ) • unitVector j)) (Ioo y x)) :
    b j ^ q * reductionIntegral h a b x y ((q : ℤ) • unitVector l) =
      ∑ r ∈ Finset.range (q + 1), (q.choose r : ℂ) * b l ^ r * factorDet a b l j ^ (q - r) *
        reductionIntegral h a b x y ((r : ℤ) • unitVector j) := by
  simp only [reductionIntegral]
  rw [← integral_const_mul]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun r hr => (hi r hr).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  have hsm : ∀ (i : Fin n) (p : ℕ), ((p : ℤ) • unitVector i : Fin n → ℤ) = Pi.single i (p : ℤ) := by
    intro i p; funext k; simp [unitVector, Pi.single_apply]
  simp only [reductionIntegrand, hsm, prod_pow_single (fun k => a k + b k * t), zpow_natCast]
  have key : b j * (a l + b l * t) = b l * (a j + b j * t) + factorDet a b l j := by
    simp only [factorDet]; ring
  rw [← mul_assoc, mul_comm (b j ^ q), mul_assoc, ← mul_pow, key, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_pow]
  ring

/-- DLMF 19.29.17: `s(t) = ∏_{α=1}^{3} √(a_α + b_α t)` (cubic case). -/
@[expose,
  dlmf 19.29.E17]
def SymmetricReduction.cubicProduct {n : ℕ} (a b : Fin n → ℂ) (t : ℝ) : ℂ :=
  ∏ α ∈ Finset.univ.filter (fun α : Fin n => (α : ℕ) < 3), (a α + b α * t) ^ (1 / 2 : ℂ)

/-- DLMF 19.29.16 (Carlson 1999, (3.5)), cubic case `h = 3`: for a permutation `α, β, γ` of
the three radicand indices,
`b_β b_γ I(𝐞_α) = d_{αβ} d_{αγ} I(-𝐞_α) + 2 b_α (s(x)/(a_α + b_α x) - s(y)/(a_α + b_α y))`,
with the three radicands in `ℂ \ (-∞, 0]` on `[y, x]`. -/
@[dlmf 19.29.E16]
theorem SymmetricReduction.reductionIntegral_cubic_recurrence {n : ℕ} (a b : Fin n → ℂ)
    {x y : ℝ} (hxy : y < x)
    {α β γ : Fin n} (hα : (α : ℕ) < 3) (hβ : (β : ℕ) < 3) (hγ : (γ : ℕ) < 3)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hslit : ∀ ε : Fin n, (ε : ℕ) < 3 → ∀ t ∈ Icc y x, a ε + b ε * t ∈ slitPlane) :
    b β * b γ * reductionIntegral 3 a b x y (unitVector α) =
      factorDet a b α β * factorDet a b α γ * reductionIntegral 3 a b x y (-unitVector α) +
        2 * b α * (cubicProduct a b x / (a α + b α * x) - cubicProduct a b y /
            (a α + b α * y)) := by
  -- the three radicands and their square roots
  set r : Fin n → ℝ → ℂ := fun ε t => linearRoot a b t ε with hr_def
  have hf : ∀ ε : Fin n, (ε : ℕ) < 3 → ∀ t ∈ Icc y x, a ε + b ε * t ∈ slitPlane := hslit
  have hne : ∀ ε : Fin n, (ε : ℕ) < 3 → ∀ t ∈ Icc y x, r ε t ≠ 0 := by
    intro ε hε t ht h
    exact slitPlane_ne_zero (hf ε hε t ht) ((cpow_eq_zero_iff _ _).mp h).1
  have hsq : ∀ ε : Fin n, ∀ t : ℝ, r ε t ^ 2 = a ε + b ε * t := fun ε t => linearRoot_sq a b t ε
  have hderiv : ∀ ε : Fin n, (ε : ℕ) < 3 → ∀ t ∈ Icc y x,
      HasDerivAt (r ε) (b ε / (2 * r ε t)) t := by
    intro ε hε t ht
    have hlin : HasDerivAt (fun t : ℝ => a ε + b ε * (t : ℂ)) (b ε) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (b ε)).const_add (a ε)
    have h := (Complex.hasStrictDerivAt_cpow_const (c := 1 / 2) (hf ε hε t ht)).hasDerivAt.comp
      t hlin
    have h0 := hne ε hε t ht
    refine h.congr_deriv ?_
    simp only [hr_def, linearRoot] at h0 ⊢
    rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, cpow_neg]
    field_simp
  have hcont : ∀ ε : Fin n, (ε : ℕ) < 3 → ContinuousOn (r ε) (Icc y x) :=
    fun ε hε t ht => (hderiv ε hε t ht).continuousAt.continuousWithinAt
  -- the product over the three radicand indices
  have hfilter : Finset.univ.filter (fun ε : Fin n => (ε : ℕ) < 3) = {α, β, γ} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro ε hε
      simp only [Finset.mem_insert, Finset.mem_singleton] at hε
      rcases hε with rfl | rfl | rfl <;> simpa
    · rw [Finset.card_insert_of_notMem (by simp [hαβ, hαγ]), Finset.card_pair hβγ]
      calc (Finset.univ.filter (fun ε : Fin n => (ε : ℕ) < 3)).card
          ≤ (Finset.range 3).card := Finset.card_le_card_of_injOn (fun ε => (ε : ℕ))
            (fun ε hε => by simpa using hε) (fun _ _ _ _ h => Fin.ext h)
        _ = 3 := Finset.card_range 3
  have hprod : ∀ (g : Fin n → ℂ), ∏ ε ∈ Finset.univ.filter (fun ε : Fin n => (ε : ℕ) < 3), g ε =
      g α * g β * g γ := by
    intro g
    rw [hfilter, Finset.prod_insert (by simp [hαβ, hαγ]), Finset.prod_pair hβγ, mul_assoc]
  -- the antiderivative and its derivative
  set G : ℝ → ℂ := fun t => r β t * r γ t / r α t with hG
  set D : ℝ → ℂ := fun t => ((b β / (2 * r β t)) * r γ t + r β t * (b γ / (2 * r γ t))) / r α t -
    r β t * r γ t * (b α / (2 * r α t)) / r α t ^ 2 with hD
  have hGd : ∀ t ∈ Icc y x, HasDerivAt G (D t) t := by
    intro t ht
    have := ((hderiv β hβ t ht).mul (hderiv γ hγ t ht)).div (hderiv α hα t ht) (hne α hα t ht)
    convert this using 1
    simp only [hD, Pi.mul_apply]
    have := hne α hα t ht
    have := hne β hβ t ht
    have := hne γ hγ t ht
    field_simp
  have hDc : ContinuousOn D (Icc y x) := by
    have hα' := hcont α hα; have hβ' := hcont β hβ; have hγ' := hcont γ hγ
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.div ?_ hα' fun t ht => hne α hα t ht
      refine ((continuousOn_const.div (continuousOn_const.mul hβ') fun t ht => ?_).mul hγ').add
        (hβ'.mul (continuousOn_const.div (continuousOn_const.mul hγ') fun t ht => ?_))
      · exact mul_ne_zero two_ne_zero (hne β hβ t ht)
      · exact mul_ne_zero two_ne_zero (hne γ hγ t ht)
    · refine ContinuousOn.div ((hβ'.mul hγ').mul (continuousOn_const.div
        (continuousOn_const.mul hα') fun t ht => mul_ne_zero two_ne_zero (hne α hα t ht)))
        (hα'.pow 2) fun t ht => pow_ne_zero 2 (hne α hα t ht)
  have hFTC : ∫ t in Ioo y x, D t = G x - G y := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxy.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hGd t (by rwa [uIcc_of_le hxy.le] at ht))
      ((hDc.mono (by rw [uIcc_of_le hxy.le])).intervalIntegrable)
  -- the two integrands on `(y, x)`
  have hI1 : ∀ t ∈ Ioo y x, reductionIntegrand 3 a b (unitVector α) t =
      r α t ^ 2 * ((r α t)⁻¹ * (r β t)⁻¹ * (r γ t)⁻¹) := by
    intro t ht
    simp only [reductionIntegrand, unitVector, prod_pow_single (fun k => a k + b k * t), zpow_one]
    rw [hprod, hsq α t]
    simp only [hr_def, linearRoot, inv_cpow_half_eq_cpow_neg_half]
    ring
  have hI2 : ∀ t ∈ Ioo y x, reductionIntegrand 3 a b (-unitVector α) t =
      (r α t ^ 2)⁻¹ * ((r α t)⁻¹ * (r β t)⁻¹ * (r γ t)⁻¹) := by
    intro t ht
    have hneg : (-unitVector α : Fin n → ℤ) = Pi.single α (-1) := by
      funext k; simp [unitVector, Pi.single_apply]; split_ifs <;> simp
    simp only [reductionIntegrand, hneg, prod_pow_single (fun k => a k + b k * t), zpow_neg_one]
    rw [hprod, hsq α t]
    simp only [hr_def, linearRoot, inv_cpow_half_eq_cpow_neg_half]
    ring
  have hinv : ∀ ε : Fin n, (ε : ℕ) < 3 → ContinuousOn (fun t => (r ε t)⁻¹) (Icc y x) :=
    fun ε hε => (hcont ε hε).inv₀ fun t ht => hne ε hε t ht
  have hcI1 : ContinuousOn (fun t => r α t ^ 2 * ((r α t)⁻¹ * (r β t)⁻¹ * (r γ t)⁻¹))
      (Icc y x) :=
    ((hcont α hα).pow 2).mul (((hinv α hα).mul (hinv β hβ)).mul (hinv γ hγ))
  have hcI2 : ContinuousOn (fun t => (r α t ^ 2)⁻¹ * ((r α t)⁻¹ * (r β t)⁻¹ * (r γ t)⁻¹))
      (Icc y x) :=
    (((hcont α hα).pow 2).inv₀ fun t ht => pow_ne_zero 2 (hne α hα t ht)).mul
      (((hinv α hα).mul (hinv β hβ)).mul (hinv γ hγ))
  have hint1 : IntegrableOn (reductionIntegrand 3 a b (unitVector α)) (Ioo y x) :=
    (hcI1.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun t ht => (hI1 t ht).symm) measurableSet_Ioo
  have hint2 : IntegrableOn (reductionIntegrand 3 a b (-unitVector α)) (Ioo y x) :=
    (hcI2.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun t ht => (hI2 t ht).symm) measurableSet_Ioo
  -- the pointwise identity
  have hpt : ∀ t ∈ Ioo y x, b β * b γ * reductionIntegrand 3 a b (unitVector α) t -
      factorDet a b α β * factorDet a b α γ * reductionIntegrand 3 a b (-unitVector α) t =
        2 * b α * D t := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have h1 := hne α hα t ht'; have h2 := hne β hβ t ht'; have h3 := hne γ hγ t ht'
    rw [hI1 t ht, hI2 t ht]
    simp only [hD, factorDet]
    have sα := hsq α t; have sβ := hsq β t; have sγ := hsq γ t
    field_simp
    linear_combination (a α * b β * b γ + b α * b β * b γ * t - b α * b β * r γ t ^ 2 -
        b α * b γ * r β t ^ 2 + b β * b γ * r α t ^ 2) * sα +
      (-b α * (a α * b γ + b α * b γ * t - b α * r γ t ^ 2)) * sβ +
      (-b α * (a α * b β - a β * b α)) * sγ
  -- assemble
  have hxα : a α + b α * x ≠ 0 := slitPlane_ne_zero (hf α hα x ⟨hxy.le, le_rfl⟩)
  have hyα : a α + b α * y ≠ 0 := slitPlane_ne_zero (hf α hα y ⟨le_rfl, hxy.le⟩)
  have hGs : ∀ t ∈ Icc y x, cubicProduct a b t / (a α + b α * t) = G t := by
    intro t ht
    have h1 := hne α hα t ht
    rw [div_eq_iff (slitPlane_ne_zero (hf α hα t ht))]
    conv_rhs => rw [← hsq α t]
    simp only [cubicProduct, hprod, hG]
    simp only [hr_def, linearRoot] at h1 ⊢
    field_simp
  rw [hGs x ⟨hxy.le, le_rfl⟩, hGs y ⟨le_rfl, hxy.le⟩, ← hFTC, ← integral_const_mul,
    ← sub_eq_iff_eq_add', reductionIntegral, reductionIntegral, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub (hint1.const_mul _) (hint2.const_mul _)]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => hpt t ht

/-! ### §19.29(iii) Examples -/

/-- DLMF 19.29.19: with `Q_j(t) = a_j + b_j t²` positive for `0 ≤ y < t < x`, `∫_y^x dt / √(Q₁(t)
Q₂(t)) = R_F(U² + a₁b₂, U² + a₂b₁, U²)` (replaces (19.14.4)–(19.14.10)).
Stronger than DLMF, which assumes that the integral converges. Without integrability both sides
are totalized values: the Bochner integral is `0`, and so is `R_F` at arguments where its
defining integral diverges (for example `Q₁ = Q₂ = 1 - t²` on `(0, 1)`, where the right side is
`R_F(0, 0, 1)`). -/
@[dlmf 19.29.E19 "stronger than DLMF: redundant hypotheses omitted"]
theorem SymmetricReduction.quadratic_first' {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 ≤ y) (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2)
     :
    ((∫ t in Ioo y x, 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) : ℝ) : ℂ) =
      symmetricEllipticRF (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ : ℝ)
        (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ : ℝ)
            (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 : ℝ) :=
  integral_quadratic_product_eq_symmetricEllipticRF hy hxy hQ

-- `_hint` is a hypothesis of the source statement; the proof does not use it.
/-- DLMF 19.29.19: with `Q_j(t) = a_j + b_j t²` positive for `0 ≤ y < t < x`,
`∫_y^x dt / √(Q₁(t) Q₂(t)) = R_F(U² + a₁b₂, U² + a₂b₁, U²)` (replaces (19.14.4)–(19.14.10)). -/
@[dlmf 19.29.E19]
theorem SymmetricReduction.quadratic_first {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 ≤ y) (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2)
    (_hint : IntegrableOn (fun t => 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (Ioo y x)) :
    ((∫ t in Ioo y x, 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) : ℝ) : ℂ) =
      symmetricEllipticRF (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ : ℝ)
        (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ : ℝ)
            (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 : ℝ) :=
  SymmetricReduction.quadratic_first' hy hxy hQ

/-- DLMF 19.29.19 for `0 < y` and both `Q_j` positive on `[y, x]`: Carlson's
Exercise 9.8-3, `Carlson.integral_quadratic_mul_quadratic` of `lean-codes`, in DLMF's notation;
the arguments of `R_F` are positive (`quadraticPairU_args_pos`). -/
@[dlmf 19.29.E19]
theorem SymmetricReduction.quadratic_first_of_pos {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 < y) (hxy : y < x)
    (hQ : ∀ t ∈ Icc y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2) :
    ((∫ t in Ioo y x, 1 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) : ℝ) : ℂ) =
      symmetricEllipticRF (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ : ℝ)
        (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ : ℝ)
            (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 : ℝ) :=
  integral_quadratic_product_eq_symmetricEllipticRF_of_pos hy hxy hQ

/-- DLMF 19.29.20: with the hypotheses of (19.29.19) and `U ≠ 0`,
`∫_y^x t² dt / √(Q₁(t) Q₂(t)) = (1/3) a₁ a₂ R_D(U² + a₁b₂, U² + a₂b₁, U²) + xy/U`. -/
@[dlmf 19.29.E20]
theorem SymmetricReduction.quadratic_second {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 ≤ y) (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2)
    (hint : IntegrableOn (fun t => t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (Ioo y x))
    (hU : quadraticPairU a₁ b₁ a₂ b₂ x y ≠ 0) :
    ((∫ t in Ioo y x, t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) : ℝ) : ℂ) =
      1 / 3 * a₁ * a₂ * symmetricEllipticRD (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ : ℝ)
          (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ : ℝ)
              (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 : ℝ) +
        ((x * y / quadraticPairU a₁ b₁ a₂ b₂ x y : ℝ) : ℂ) := by
  sorry

/-- DLMF 19.29.21: with the hypotheses of (19.29.19), `U ≠ 0` and `y > 0` (needed for
convergence at `t = 0`),
`∫_y^x dt / (t² √(Q₁(t) Q₂(t))) = (1/3) b₁ b₂ R_D(U² + a₁b₂, U² + a₂b₁, U²) + (xyU)⁻¹`. -/
@[dlmf 19.29.E21]
theorem SymmetricReduction.quadratic_third {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 < y) (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2)
    (hint : IntegrableOn (fun t => 1 / (t ^ 2 * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))))
      (Ioo y x))
    (hU : quadraticPairU a₁ b₁ a₂ b₂ x y ≠ 0) :
    ((∫ t in Ioo y x, 1 / (t ^ 2 * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) : ℝ) : ℂ) =
      1 / 3 * b₁ * b₂ * symmetricEllipticRD (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ : ℝ)
          (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ : ℝ)
              (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 : ℝ) +
        (((x * y * quadraticPairU a₁ b₁ a₂ b₂ x y)⁻¹ : ℝ) : ℂ) := by
  sorry

/-- DLMF 19.29.iii.p1: when both square roots in (19.29.22) vanish (`U = 0`), the integrals of
(19.29.20) and (19.29.21) are `R_G(a₁b₂, a₂b₁, 0)` times `-2/(b₁b₂)` and `-2/(a₁a₂)`, by
(19.27.8). Stated with `0 < y` (for the second integral) and `b₁ b₂ ≠ 0`, `a₁ a₂ ≠ 0`. -/
@[dlmf 19.29.iii]
theorem SymmetricReduction.quadratic_degenerate {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 < y) (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2)
    (hy0 : (a₁ + b₁ * y ^ 2) * (a₂ + b₂ * y ^ 2) = 0)
    (hx0 : (a₁ + b₁ * x ^ 2) * (a₂ + b₂ * x ^ 2) = 0) (hb : b₁ * b₂ ≠ 0) (ha : a₁ * a₂ ≠ 0)
    (hint₁ : IntegrableOn (fun t => t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) (Ioo y x))
    (hint₂ : IntegrableOn (fun t => 1 / (t ^ 2 * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))))
      (Ioo y x)) :
    ((∫ t in Ioo y x, t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) : ℝ) : ℂ) =
        -2 / (b₁ * b₂) * symmetricEllipticRG (a₁ * b₂ : ℝ) (a₂ * b₁ : ℝ) 0 ∧
      ((∫ t in Ioo y x, 1 / (t ^ 2 * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) : ℝ) : ℂ) =
        -2 / (a₁ * a₂) * symmetricEllipticRG (a₁ * b₂ : ℝ) (a₂ * b₁ : ℝ) 0 := by
  sorry

/-- DLMF 19.29.23 (the case `x = ∞` of (19.29.19), `U` found by taking the limit): for
`0 ≤ b ≤ y`, `0 < y`,
`∫_y^∞ dt / √((t² + a²)(t² - b²)) = R_F(y² + a², y² - b², y²)`. -/
@[dlmf 19.29.E23]
theorem SymmetricReduction.quadratic_infinite {a b y : ℝ} (hb : 0 ≤ b) (hby : b ≤ y) (hy : 0 < y) :
    ((∫ t in Ioi y, 1 / √((t ^ 2 + a ^ 2) * (t ^ 2 - b ^ 2)) : ℝ) : ℂ) =
      symmetricEllipticRF (y ^ 2 + a ^ 2 : ℝ) (y ^ 2 - b ^ 2 : ℝ) (y ^ 2 : ℝ) := by
  have h := integral_Ioi_quadratic_product_eq_symmetricEllipticRF (a₁ := a ^ 2) (b₁ := 1)
    (a₂ := -b ^ 2) (b₂ := 1) hy.le
    (fun t (ht : y < t) => ⟨by nlinarith [sq_nonneg a], by nlinarith⟩)
    (by norm_num)
  have e : (fun t : ℝ => 1 / √((t ^ 2 + a ^ 2) * (t ^ 2 - b ^ 2))) =
      fun t => 1 / √((a ^ 2 + 1 * t ^ 2) * (-b ^ 2 + 1 * t ^ 2)) := by
    funext t; ring_nf
  rw [e, h]
  congr 2 <;> ring

/-- DLMF 19.29.25: `S_j = (√Q_j(x) + √Q_j(y))² - h_j (x - y)²` for
`Q_j(t) = f_j + g_j t + h_j t²`. -/
@[expose,
  dlmf 19.29.E25]
def SymmetricReduction.quadraticS (f g h x y : ℝ) : ℝ :=
  (√(f + g * x + h * x ^ 2) + √(f + g * y + h * y ^ 2)) ^ 2 - h * (x - y) ^ 2

/-- DLMF 19.29.25: `D_{jl} = 2 f_j h_l + 2 h_j f_l - g_j g_l`. -/
@[expose,
  dlmf 19.29.E25]
def SymmetricReduction.quadraticD (f₁ g₁ h₁ f₂ g₂ h₂ : ℝ) : ℝ := 2 * f₁ * h₂ + 2 * h₁ * f₂ - g₁ * g₂

/-- DLMF 19.29.24 with 19.29.25: the right side `4 R_F(U, U + D₁₂ + V, U + D₁₂ - V)` with
`(x - y)² U = S₁ S₂` and `V = √(D₁₂² - D₁₁ D₂₂)` (principal complex square root: the
variables of `R_F` are real and nonnegative unless both quadratics have real zeros and those of
`Q₁` interlace those of `Q₂`, 19.29.iii.p2). -/
@[expose,
  dlmf 19.29.E24, dlmf 19.29.E25]
def SymmetricReduction.quadraticRF (S₁ S₂ D₁₁ D₁₂ D₂₂ x y : ℝ) : ℂ :=
  4 * symmetricEllipticRF (S₁ * S₂ / (x - y) ^ 2 : ℝ)
    ((S₁ * S₂ / (x - y) ^ 2 + D₁₂ : ℝ) + ((D₁₂ ^ 2 - D₁₁ * D₂₂ : ℝ) : ℂ) ^ (1 / 2 : ℂ))
    ((S₁ * S₂ / (x - y) ^ 2 + D₁₂ : ℝ) - ((D₁₂ ^ 2 - D₁₁ * D₂₂ : ℝ) : ℂ) ^ (1 / 2 : ℂ))

/-- DLMF 19.29.24: for `Q_j(t) = f_j + g_j t + h_j t²` both positive on `(y, x)`,
`∫_y^x dt / √(Q₁(t) Q₂(t)) = 4 R_F(U, U + D₁₂ + V, U + D₁₂ - V)` with (19.29.25). -/
@[dlmf 19.29.E24]
theorem SymmetricReduction.two_quadratics {f₁ g₁ h₁ f₂ g₂ h₂ x y : ℝ} (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < f₁ + g₁ * t + h₁ * t ^ 2 ∧ 0 < f₂ + g₂ * t + h₂ * t ^ 2)
    (hint : IntegrableOn
      (fun t => 1 / √((f₁ + g₁ * t + h₁ * t ^ 2) * (f₂ + g₂ * t + h₂ * t ^ 2))) (Ioo y x)) :
    ((∫ t in Ioo y x,
        1 / √((f₁ + g₁ * t + h₁ * t ^ 2) * (f₂ + g₂ * t + h₂ * t ^ 2)) : ℝ) : ℂ) =
      quadraticRF (quadraticS f₁ g₁ h₁ x y) (quadraticS f₂ g₂ h₂ x y)
        (quadraticD f₁ g₁ h₁ f₁ g₁ h₁) (quadraticD f₁ g₁ h₁ f₂ g₂ h₂)
        (quadraticD f₂ g₂ h₂ f₂ g₂ h₂) x y := by
  sorry

/-- A linear function positive on `(y, x)` is nonnegative at both endpoints. -/
private lemma linear_endpoints_nonneg {c d x y : ℝ} (hxy : y < x)
    (h : ∀ t ∈ Ioo y x, 0 < c + d * t) :
    0 ≤ c + d * x ∧ 0 ≤ c + d * y := by
  have hc : IsClosed {t : ℝ | 0 ≤ c + d * t} :=
    isClosed_le continuous_const (continuous_const.add (continuous_const.mul continuous_id))
  have hsub : Icc y x ⊆ {t : ℝ | 0 ≤ c + d * t} := by
    rw [← closure_Ioo hxy.ne]
    exact hc.closure_subset_iff.mpr fun t ht => (h t ht).le
  exact ⟨hsub ⟨hxy.le, le_rfl⟩, hsub ⟨le_rfl, hxy.le⟩⟩

/-- DLMF 19.29.26: if `Q₁(t) = (a₁ + b₁ t)(a₂ + b₂ t)` with both linear factors positive on
`(y, x)` (hence on `[y, x]` nonnegative), then `S₁ = (X₁ Y₂ + Y₁ X₂)²`; the algebraic part:
this agrees with `S₁` of (19.29.25) for `Q₁ = a₁a₂ + (a₁b₂ + a₂b₁) t + b₁b₂ t²`. -/
@[dlmf 19.29.E26]
theorem SymmetricReduction.quadraticS_linear_mul {a₁ b₁ a₂ b₂ x y : ℝ} (hx₁ : 0 ≤ a₁ + b₁ * x)
    (hx₂ : 0 ≤ a₂ + b₂ * x) (hy₁ : 0 ≤ a₁ + b₁ * y) (hy₂ : 0 ≤ a₂ + b₂ * y) :
    quadraticS (a₁ * a₂) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) x y =
      (√(a₁ + b₁ * x) * √(a₂ + b₂ * y) + √(a₁ + b₁ * y) * √(a₂ + b₂ * x)) ^ 2 := by
  have e : ∀ t : ℝ, a₁ * a₂ + (a₁ * b₂ + a₂ * b₁) * t + b₁ * b₂ * t ^ 2 =
      (a₁ + b₁ * t) * (a₂ + b₂ * t) := fun t => by ring
  simp only [quadraticS, e, Real.sqrt_mul hx₁, Real.sqrt_mul hy₁]
  have s1 := Real.sq_sqrt hx₁; have s2 := Real.sq_sqrt hx₂
  have s3 := Real.sq_sqrt hy₁; have s4 := Real.sq_sqrt hy₂
  linear_combination (√(a₂ + b₂ * x) - √(a₂ + b₂ * y)) * (√(a₂ + b₂ * x) + √(a₂ + b₂ * y)) * s1 +
    (-√(a₁ + b₁ * y) ^ 2 + a₁ + b₁ * x) * s2 + (√(a₂ + b₂ * y) ^ 2 - a₂ - b₂ * x) * s3 +
    (-b₁ * (x - y)) * s4

/-- DLMF 19.29.26: for `Q₁(t) = (a₁ + b₁ t)(a₂ + b₂ t)`, both factors positive on `(y, x)`, and
`Q₂(t) = f₂ + g₂ t + h₂ t²` positive on `(y, x)`, (19.29.24) holds with
`S₁ = (X₁Y₂ + Y₁X₂)²`, `D₁₂ = 2a₁a₂h₂ + 2b₁b₂f₂ - (a₁b₂ + a₂b₁)g₂`, `D₁₁ = -(a₁b₂ - a₂b₁)²`.
Derived from (19.29.24). -/
@[dlmf 19.29.E26]
theorem SymmetricReduction.linear_linear_quadratic {a₁ b₁ a₂ b₂ f₂ g₂ h₂ x y : ℝ} (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ∧ 0 < a₂ + b₂ * t ∧ 0 < f₂ + g₂ * t + h₂ * t ^ 2)
    (hint : IntegrableOn
      (fun t => 1 / √((a₁ + b₁ * t) * (a₂ + b₂ * t) * (f₂ + g₂ * t + h₂ * t ^ 2))) (Ioo y x)) :
    ((∫ t in Ioo y x,
        1 / √((a₁ + b₁ * t) * (a₂ + b₂ * t) * (f₂ + g₂ * t + h₂ * t ^ 2)) : ℝ) : ℂ) =
      quadraticRF ((√(a₁ + b₁ * x) * √(a₂ + b₂ * y) + √(a₁ + b₁ * y) * √(a₂ + b₂ * x)) ^ 2)
        (quadraticS f₂ g₂ h₂ x y) (-(a₁ * b₂ - a₂ * b₁) ^ 2)
        (2 * a₁ * a₂ * h₂ + 2 * b₁ * b₂ * f₂ - (a₁ * b₂ + a₂ * b₁) * g₂)
        (quadraticD f₂ g₂ h₂ f₂ g₂ h₂) x y := by
  have e : ∀ t : ℝ, a₁ * a₂ + (a₁ * b₂ + a₂ * b₁) * t + b₁ * b₂ * t ^ 2 =
      (a₁ + b₁ * t) * (a₂ + b₂ * t) := fun t => by ring
  obtain ⟨hx₁, hy₁⟩ := linear_endpoints_nonneg hxy fun t ht => (hQ t ht).1
  obtain ⟨hx₂, hy₂⟩ := linear_endpoints_nonneg hxy fun t ht => (hQ t ht).2.1
  have H := SymmetricReduction.two_quadratics (f₁ := a₁ * a₂) (g₁ := a₁ * b₂ + a₂ * b₁)
      (h₁ := b₁ * b₂)
    (f₂ := f₂) (g₂ := g₂) (h₂ := h₂) hxy
    (fun t ht => ⟨by rw [e]; exact mul_pos (hQ t ht).1 (hQ t ht).2.1, (hQ t ht).2.2⟩)
    (by simpa only [e] using hint)
  rw [quadraticS_linear_mul hx₁ hx₂ hy₁ hy₂] at H
  have eD11 : quadraticD (a₁ * a₂) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) (a₁ * a₂) (a₁ * b₂ + a₂ * b₁)
      (b₁ * b₂) = -(a₁ * b₂ - a₂ * b₁) ^ 2 := by unfold quadraticD; ring
  have eD12 : quadraticD (a₁ * a₂) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) f₂ g₂ h₂ =
      2 * a₁ * a₂ * h₂ + 2 * b₁ * b₂ * f₂ - (a₁ * b₂ + a₂ * b₁) * g₂ := by unfold quadraticD; ring
  rw [eD11, eD12] at H
  rw [← H]
  simp only [e]

/-- DLMF 19.29.27, the cubic case `a₂ = 1`, `b₂ = 0` of (19.29.26): for `a₁ + b₁ t` and
`Q₂(t) = f₂ + g₂ t + h₂ t²` positive on `(y, x)`, (19.29.24) holds with `S₁ = (X₁ + Y₁)²`,
`D₁₂ = 2a₁h₂ - b₁g₂`, `D₁₁ = -b₁²`. -/
@[dlmf 19.29.E27]
theorem SymmetricReduction.linear_quadratic {a₁ b₁ f₂ g₂ h₂ x y : ℝ} (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ∧ 0 < f₂ + g₂ * t + h₂ * t ^ 2)
    (hint : IntegrableOn (fun t => 1 / √((a₁ + b₁ * t) * (f₂ + g₂ * t + h₂ * t ^ 2))) (Ioo y x)) :
    ((∫ t in Ioo y x, 1 / √((a₁ + b₁ * t) * (f₂ + g₂ * t + h₂ * t ^ 2)) : ℝ) : ℂ) =
      quadraticRF ((√(a₁ + b₁ * x) + √(a₁ + b₁ * y)) ^ 2) (quadraticS f₂ g₂ h₂ x y) (-b₁ ^ 2)
        (2 * a₁ * h₂ - b₁ * g₂) (quadraticD f₂ g₂ h₂ f₂ g₂ h₂) x y := by
  have H := SymmetricReduction.linear_linear_quadratic (a₁ := a₁) (b₁ := b₁) (a₂ := 1) (b₂ := 0)
    (f₂ := f₂) (g₂ := g₂) (h₂ := h₂) hxy
    (fun t ht => ⟨(hQ t ht).1, by norm_num, (hQ t ht).2⟩) (by simpa using hint)
  simp only [zero_mul, add_zero, mul_one, Real.sqrt_one, mul_zero, one_mul,
    zero_add] at H
  rw [H]
  congr 1
  ring

/-- DLMF 19.29.28 with 19.29.29: for `0 ≤ a ≤ y < x`,
`∫_y^x dt / √(t³ - a³) = 4 R_F(U, U - 3a + 2√3 a, U - 3a - 2√3 a)`, where
`(x - y)² U = (√(x - a) + √(y - a))² ((ξ + η)² - (x - y)²)`, `ξ = √(x² + ax + a²)`,
`η = √(y² + ay + a²)`. DLMF allows `a = y = 0`, where the integral diverges; `0 < y` is
assumed. -/
@[dlmf 19.29.E28, dlmf 19.29.E29]
theorem SymmetricReduction.cube_difference {a x y : ℝ} (ha : 0 ≤ a) (hay : a ≤ y) (hy : 0 < y)
    (hxy : y < x) :
    ((∫ t in Ioo y x, 1 / √(t ^ 3 - a ^ 3) : ℝ) : ℂ) =
      4 * symmetricEllipticRF ((√(x - a) + √(y - a)) ^ 2 *
            ((√(x ^ 2 + a * x + a ^ 2) + √(y ^ 2 + a * y + a ^ 2)) ^ 2 - (x - y) ^ 2) /
              (x - y) ^ 2 : ℝ)
        ((√(x - a) + √(y - a)) ^ 2 *
            ((√(x ^ 2 + a * x + a ^ 2) + √(y ^ 2 + a * y + a ^ 2)) ^ 2 - (x - y) ^ 2) /
              (x - y) ^ 2 - 3 * a + 2 * √3 * a : ℝ)
        ((√(x - a) + √(y - a)) ^ 2 *
            ((√(x ^ 2 + a * x + a ^ 2) + √(y ^ 2 + a * y + a ^ 2)) ^ 2 - (x - y) ^ 2) /
              (x - y) ^ 2 - 3 * a - 2 * √3 * a : ℝ) := by
  sorry

/-- DLMF 19.29.31: `(x - y)² U = (√Q(x²) + √Q(y²))² - h (x² - y²)²`, `Q(s) = f + g s + h s²`. -/
@[expose,
  dlmf 19.29.E31]
def SymmetricReduction.biquadraticU (f g h x y : ℝ) : ℝ :=
  ((√(f + g * x ^ 2 + h * x ^ 4) + √(f + g * y ^ 2 + h * y ^ 4)) ^ 2 -
    h * (x ^ 2 - y ^ 2) ^ 2) / (x - y) ^ 2

/-- DLMF 19.29.30: if `Q(t²) = f + g t² + h t⁴` is positive and monotonic for `y < t < x`, then
`∫_y^x dt / √Q(t²) = 2 R_F(U, U - g + 2√(fh), U - g - 2√(fh))` with (19.29.31) (`√(fh)` the
principal complex square root). -/
@[dlmf 19.29.E30]
theorem SymmetricReduction.biquadratic {f g h x y : ℝ} (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < f + g * t ^ 2 + h * t ^ 4)
    (hmono : MonotoneOn (fun t => f + g * t ^ 2 + h * t ^ 4) (Ioo y x) ∨
      AntitoneOn (fun t => f + g * t ^ 2 + h * t ^ 4) (Ioo y x))
    (hint : IntegrableOn (fun t => 1 / √(f + g * t ^ 2 + h * t ^ 4)) (Ioo y x)) :
    ((∫ t in Ioo y x, 1 / √(f + g * t ^ 2 + h * t ^ 4) : ℝ) : ℂ) =
      2 * symmetricEllipticRF (biquadraticU f g h x y : ℝ)
        ((biquadraticU f g h x y - g : ℝ) + 2 * ((f * h : ℝ) : ℂ) ^ (1 / 2 : ℂ))
        ((biquadraticU f g h x y - g : ℝ) - 2 * ((f * h : ℝ) : ℂ) ^ (1 / 2 : ℂ)) := by
  sorry

/-- DLMF 19.29.32 with 19.29.33: for `0 ≤ y < x` (DLMF: `0 ≤ y ≤ x`; `x = y` is excluded since
`U` is then undefined) and `a ≠ 0` or `y > 0` (convergence),
`∫_y^x dt / √(t⁴ + a⁴) = 2 R_F(U, U + 2a², U - 2a²)`,
`(x - y)² U = (√(x⁴ + a⁴) + √(y⁴ + a⁴))² - (x² - y²)²`. -/
@[dlmf 19.29.E32, dlmf 19.29.E33]
theorem SymmetricReduction.quartic_plus {a x y : ℝ} (hy : 0 ≤ y) (hxy : y < x)
    (ha : a ≠ 0 ∨ 0 < y) :
    ((∫ t in Ioo y x, 1 / √(t ^ 4 + a ^ 4) : ℝ) : ℂ) =
      2 * symmetricEllipticRF (((√(x ^ 4 + a ^ 4) + √(y ^ 4 + a ^ 4)) ^ 2 - (x ^ 2 - y ^ 2) ^ 2) /
            (x - y) ^ 2 : ℝ)
        (((√(x ^ 4 + a ^ 4) + √(y ^ 4 + a ^ 4)) ^ 2 - (x ^ 2 - y ^ 2) ^ 2) / (x - y) ^ 2 +
          2 * a ^ 2 : ℝ)
        (((√(x ^ 4 + a ^ 4) + √(y ^ 4 + a ^ 4)) ^ 2 - (x ^ 2 - y ^ 2) ^ 2) / (x - y) ^ 2 -
          2 * a ^ 2 : ℝ) := by
  have hpos : ∀ t ∈ Ioo y x, 0 < a ^ 4 + 0 * t ^ 2 + 1 * t ^ 4 := by
    intro t ht
    have : 0 < t := lt_of_le_of_lt hy ht.1
    positivity
  have hmono : MonotoneOn (fun t : ℝ => a ^ 4 + 0 * t ^ 2 + 1 * t ^ 4) (Ioo y x) := by
    intro s hs t _ hst
    have : 0 ≤ s := hy.trans hs.1.le
    simp only [zero_mul, add_zero, one_mul]
    gcongr
  have hcont : ContinuousOn (fun t : ℝ => 1 / √(a ^ 4 + 0 * t ^ 2 + 1 * t ^ 4)) (Icc y x) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => ?_
    have : 0 < a ^ 4 + 0 * t ^ 2 + 1 * t ^ 4 := by
      rcases ha with ha | ha
      · have := pow_pos (pow_pos (abs_pos.mpr ha) 2) 2
        rw [← pow_mul, pow_abs] at this
        have := abs_nonneg (a ^ 4)
        have h4 : |a ^ 4| = a ^ 4 := abs_of_nonneg (by positivity)
        have : 0 ≤ t ^ 4 := by have : 0 ≤ t := hy.trans ht.1; positivity
        nlinarith
      · have : 0 < t := ha.trans_le ht.1
        positivity
    exact (Real.sqrt_pos.mpr this).ne'
  have H := SymmetricReduction.biquadratic (f := a ^ 4) (g := 0) (h := 1) hxy hpos (Or.inl hmono)
    ((hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
  have hs : ((a ^ 4 * 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((a ^ 2 : ℝ) : ℂ) := by
    rw [Carlson.ofReal_cpow_half (by positivity), show a ^ 4 * 1 = (a ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg a)]
  have e' : ∀ t : ℝ, a ^ 4 + 0 * t ^ 2 + t ^ 4 = t ^ 4 + a ^ 4 := fun t => by ring
  simp only [biquadraticU, hs, one_mul, sub_zero, e'] at H
  rw [H]
  push_cast
  ring_nf

end DLMF.EllipticIntegrals
