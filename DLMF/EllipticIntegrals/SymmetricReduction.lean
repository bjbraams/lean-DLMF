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
import DLMF.EllipticIntegrals.SymmetricComplete
public import DLMF.EllipticIntegrals.SymmetricReductionIdentities
import DLMF.EllipticIntegrals.SymmetricReductionQuadratic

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
* **Proof of (19.29.24).** For a base point `a` with `Q₁(a) Q₂(a) > 0`, the map
  `t ↦ U(a, t)` is strictly decreasing from `∞` to `U(a, x)` on `(a, x)`, with
  `4 U'² Q₁ Q₂ = c(U)`, `c(v) = v (v² + 2 D₁₂ v + D₁₁ D₂₂)`; this substitution turns the
  integral over `(a, x)` into `∫_{U(a,x)}^∞ 2 dv/√c(v)`, which is `4 R_F(U, U + D₁₂ ± V)`
  (`SymmetricReduction.TwoQuadratics` in `DLMF.EllipticIntegrals.SymmetricReductionIdentities`).
  Letting `a ↓ y` (`U(a, x)` decreases to `U(y, x)`) covers zeros of `Q_j` at both endpoints.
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
  set sx := ∏ α ∈ Finset.univ.filter (fun α : Fin n => (α : ℕ) < h),
    (a α + b α * x) ^ (1 / 2 : ℂ)
  have hsx0 : sx ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α _ => by
    rw [Ne, cpow_eq_zero_iff, not_and_or]
    exact Or.inl (hnz α x ⟨hxy.le, le_rfl⟩)
  have hxy' : ((x : ℂ) - y) ≠ 0 := sub_ne_zero.mpr (ofReal_injective.ne hxy.ne')
  refine ⟨∅, 0, Polynomial.C (reductionIntegral h a b x y m / (sx * (x - y))) *
    (Polynomial.X - Polynomial.C (y : ℂ)), Polynomial.C 1, by simp, fun _ _ => by simp, ?_⟩
  simp only [Finset.sum_empty, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, sub_self, mul_zero, sub_zero, div_one, zero_add]
  field_simp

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
    intro t _
    simp only [reductionIntegrand, unitVector, prod_pow_single (fun k => a k + b k * t), zpow_one]
    rw [hprod, hsq α t]
    simp only [hr_def, linearRoot, inv_cpow_half_eq_cpow_neg_half]
    ring
  have hI2 : ∀ t ∈ Ioo y x, reductionIntegrand 3 a b (-unitVector α) t =
      (r α t ^ 2)⁻¹ * ((r α t)⁻¹ * (r β t)⁻¹ * (r γ t)⁻¹) := by
    intro t _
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

namespace SymmetricReduction.Reciprocal

/-- The `U` of (19.29.19) is invariant under `t ↦ 1/t` combined with the exchange `a_j ↔ b_j`:
`U(b₁, a₁, b₂, a₂; 1/y, 1/x) = U(a₁, b₁, a₂, b₂; x, y)`. This reduces (19.29.21) to (19.29.20). -/
lemma quadraticPairU_inv (a₁ b₁ a₂ b₂ : ℝ) {x y : ℝ} (hy : 0 < y) (hxy : y < x) :
    quadraticPairU b₁ a₁ b₂ a₂ (1 / y) (1 / x) = quadraticPairU a₁ b₁ a₂ b₂ x y := by
  have hx : 0 < x := hy.trans hxy
  have e : ∀ z : ℝ, 0 < z → √((b₁ + a₁ * (1 / z) ^ 2) * (b₂ + a₂ * (1 / z) ^ 2)) =
      √((a₁ + b₁ * z ^ 2) * (a₂ + b₂ * z ^ 2)) / z ^ 2 := fun z hz => by
    rw [show (b₁ + a₁ * (1 / z) ^ 2) * (b₂ + a₂ * (1 / z) ^ 2) =
        (a₁ + b₁ * z ^ 2) * (a₂ + b₂ * z ^ 2) / (z ^ 2) ^ 2 by field_simp; ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  unfold quadraticPairU
  rw [e x hx, e y hy]
  have h1 : x ^ 2 - y ^ 2 ≠ 0 := by nlinarith
  have h2 : (1 / y) ^ 2 - (1 / x) ^ 2 = (x ^ 2 - y ^ 2) / (x ^ 2 * y ^ 2) := by
    field_simp
  rw [h2]
  field_simp
  ring

/-- `s ↦ 1/s` maps `(1/x, 1/y)` onto `(y, x)` for `0 < y < x`. -/
lemma image_inv_Ioo {x y : ℝ} (hy : 0 < y) (hxy : y < x) :
    (fun s : ℝ => s⁻¹) '' Ioo (1 / x) (1 / y) = Ioo y x := by
  have hx : 0 < x := hy.trans hxy
  ext t
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    have hs : 0 < s := (one_div_pos.mpr hx).trans h1
    refine ⟨?_, ?_⟩
    · rw [lt_inv_comm₀ hy hs]; simpa using h2
    · rw [inv_lt_comm₀ hs hx]; simpa using h1
  · rintro ⟨h1, h2⟩
    have ht : 0 < t := hy.trans h1
    refine ⟨t⁻¹, ⟨?_, ?_⟩, inv_inv t⟩
    · rw [one_div]; exact inv_strictAnti₀ ht h2
    · rw [one_div]; exact inv_strictAnti₀ hy h1

/-- The integrand of (19.29.21) after `t = 1/s`, with the Jacobian `1/s²`, is the integrand of
(19.29.20) with `a_j ↔ b_j`. -/
lemma inv_sq_mul_sqrt_inv (a₁ b₁ a₂ b₂ : ℝ) {s : ℝ} (hs : 0 < s) :
    |-(s ^ 2)⁻¹| • (1 / (s⁻¹ ^ 2 * √((a₁ + b₁ * s⁻¹ ^ 2) * (a₂ + b₂ * s⁻¹ ^ 2)))) =
      s ^ 2 / √((b₁ + a₁ * s ^ 2) * (b₂ + a₂ * s ^ 2)) := by
  have e : (a₁ + b₁ * s⁻¹ ^ 2) * (a₂ + b₂ * s⁻¹ ^ 2) =
      (b₁ + a₁ * s ^ 2) * (b₂ + a₂ * s ^ 2) / (s ^ 2) ^ 2 := by field_simp; ring
  simp only [smul_eq_mul, abs_neg, abs_inv, abs_pow, abs_of_pos hs]
  rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  rcases eq_or_ne (√((b₁ + a₁ * s ^ 2) * (b₂ + a₂ * s ^ 2))) 0 with h0 | _
  · simp [h0]
  · field_simp

/-- The derivative of `s ↦ 1/s` on `(1/x, 1/y)`, for the change of variables. -/
lemma hasDerivWithinAt_inv {x y : ℝ} (hy : 0 < y) (hxy : y < x) :
    ∀ s ∈ Ioo (1 / x) (1 / y), HasDerivWithinAt (fun s : ℝ => s⁻¹) (-(s ^ 2)⁻¹)
      (Ioo (1 / x) (1 / y)) s := fun _ hs =>
  (hasDerivAt_inv ((one_div_pos.mpr (hy.trans hxy)).trans hs.1).ne').hasDerivWithinAt

/-- The substitution `t = 1/s` behind (19.29.21):
`∫_y^x dt/(t² √(Q₁(t) Q₂(t))) = ∫_{1/x}^{1/y} s² ds/√((b₁ + a₁ s²)(b₂ + a₂ s²))`. -/
lemma integral_inv_sq_mul_sqrt_eq (a₁ b₁ a₂ b₂ : ℝ) {x y : ℝ} (hy : 0 < y) (hxy : y < x) :
    ∫ t in Ioo y x, 1 / (t ^ 2 * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) =
      ∫ s in Ioo (1 / x) (1 / y), s ^ 2 / √((b₁ + a₁ * s ^ 2) * (b₂ + a₂ * s ^ 2)) := by
  have hinj : InjOn (fun s : ℝ => s⁻¹) (Ioo (1 / x) (1 / y)) := fun s _ t _ h => inv_injective h
  rw [← image_inv_Ioo hy hxy, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (hasDerivWithinAt_inv hy hxy) hinj]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs =>
    inv_sq_mul_sqrt_inv a₁ b₁ a₂ b₂ ((one_div_pos.mpr (hy.trans hxy)).trans hs.1)

/-- The integrability hypothesis of (19.29.21) gives that of (19.29.20) with `a_j ↔ b_j` on
`(1/x, 1/y)`. -/
lemma integrableOn_inv {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 < y) (hxy : y < x)
    (hint : IntegrableOn (fun t => 1 / (t ^ 2 * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))))
      (Ioo y x)) :
    IntegrableOn (fun s => s ^ 2 / √((b₁ + a₁ * s ^ 2) * (b₂ + a₂ * s ^ 2)))
      (Ioo (1 / x) (1 / y)) := by
  have hinj : InjOn (fun s : ℝ => s⁻¹) (Ioo (1 / x) (1 / y)) := fun s _ t _ h => inv_injective h
  rw [← image_inv_Ioo hy hxy, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioo (hasDerivWithinAt_inv hy hxy) hinj] at hint
  exact hint.congr_fun (fun s hs =>
    inv_sq_mul_sqrt_inv a₁ b₁ a₂ b₂ ((one_div_pos.mpr (hy.trans hxy)).trans hs.1))
    measurableSet_Ioo

/-- The positivity hypothesis of (19.29.21) gives that of (19.29.20) with `a_j ↔ b_j` on
`(1/x, 1/y)`. -/
lemma pos_inv {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 < y) (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < a₁ + b₁ * t ^ 2 ∧ 0 < a₂ + b₂ * t ^ 2) :
    ∀ s ∈ Ioo (1 / x) (1 / y), 0 < b₁ + a₁ * s ^ 2 ∧ 0 < b₂ + a₂ * s ^ 2 := by
  intro s hs
  have hs0 : 0 < s := (one_div_pos.mpr (hy.trans hxy)).trans hs.1
  have h := hQ s⁻¹ (by rw [← image_inv_Ioo hy hxy]; exact mem_image_of_mem _ hs)
  have e : ∀ c d : ℝ, c + d * s ^ 2 = s ^ 2 * (d + c * s⁻¹ ^ 2) := fun c d => by
    field_simp; ring
  rw [e b₁ a₁, e b₂ a₂]
  exact ⟨mul_pos (by positivity) h.1, mul_pos (by positivity) h.2⟩

/-- (19.29.21) from the instance of (19.29.20) with `a_j ↔ b_j` on `(1/x, 1/y)`: the `R_D`
arguments agree up to the order of the first two (`R_D` is symmetric in them), and
`(1/y)(1/x)/U = (xyU)⁻¹`. -/
lemma quadratic_third_of_eq {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 < y) (hxy : y < x)
    (H : ((∫ s in Ioo (1 / x) (1 / y), s ^ 2 / √((b₁ + a₁ * s ^ 2) * (b₂ + a₂ * s ^ 2)) : ℝ) :
        ℂ) =
      1 / 3 * b₁ * b₂ * symmetricEllipticRD (quadraticPairU b₁ a₁ b₂ a₂ (1 / y) (1 / x) ^ 2 +
          b₁ * a₂ : ℝ) (quadraticPairU b₁ a₁ b₂ a₂ (1 / y) (1 / x) ^ 2 + b₂ * a₁ : ℝ)
              (quadraticPairU b₁ a₁ b₂ a₂ (1 / y) (1 / x) ^ 2 : ℝ) +
        (((1 / y) * (1 / x) / quadraticPairU b₁ a₁ b₂ a₂ (1 / y) (1 / x) : ℝ) : ℂ)) :
    ((∫ t in Ioo y x, 1 / (t ^ 2 * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) : ℝ) : ℂ) =
      1 / 3 * b₁ * b₂ * symmetricEllipticRD (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₁ * b₂ : ℝ)
          (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 + a₂ * b₁ : ℝ)
              (quadraticPairU a₁ b₁ a₂ b₂ x y ^ 2 : ℝ) +
        (((x * y * quadraticPairU a₁ b₁ a₂ b₂ x y)⁻¹ : ℝ) : ℂ) := by
  rw [integral_inv_sq_mul_sqrt_eq a₁ b₁ a₂ b₂ hy hxy, H, quadraticPairU_inv a₁ b₁ a₂ b₂ hy hxy,
    symmetricEllipticRD_comm]
  congr 4
  · ring
  · ring
  · field_simp

end SymmetricReduction.Reciprocal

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
        ((x * y / quadraticPairU a₁ b₁ a₂ b₂ x y : ℝ) : ℂ) :=
  SymmetricReduction.QuadraticSecond.quadratic_second_aux hy hxy hQ hint hU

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
  have hx : 0 < x := hy.trans hxy
  have hU' := (Reciprocal.quadraticPairU_inv a₁ b₁ a₂ b₂ hy hxy).trans_ne hU
  exact Reciprocal.quadratic_third_of_eq hy hxy (SymmetricReduction.quadratic_second
    (one_div_pos.mpr hx).le (one_div_lt_one_div_of_lt hy hxy) (Reciprocal.pos_inv hy hxy hQ)
    (Reciprocal.integrableOn_inv hy hxy hint) hU')

namespace SymmetricReduction.Degenerate

/-- The substitution of the degenerate case of (19.29.20), (19.29.21):
`t(θ)² = y² + (x² - y²) sin²θ`, which maps `(0, π/2)` onto `(y, x)`. -/
def radius (x y θ : ℝ) : ℝ := √(y ^ 2 + (x ^ 2 - y ^ 2) * Real.sin θ ^ 2)

/-- The radicand of `radius` is at least `y²`. -/
lemma sq_le_radicand {x y : ℝ} (hxy : y < x) (hy : 0 < y) (θ : ℝ) :
    y ^ 2 ≤ y ^ 2 + (x ^ 2 - y ^ 2) * Real.sin θ ^ 2 := by
  have : 0 ≤ x ^ 2 - y ^ 2 := by nlinarith
  have := sq_nonneg (Real.sin θ)
  nlinarith

/-- `radius x y θ` is positive. -/
lemma radius_pos {x y : ℝ} (hxy : y < x) (hy : 0 < y) (θ : ℝ) : 0 < radius x y θ :=
  Real.sqrt_pos.mpr ((pow_pos hy 2).trans_le (sq_le_radicand hxy hy θ))

/-- `radius x y θ² = y² + (x² - y²) sin²θ`. -/
lemma radius_sq {x y : ℝ} (hxy : y < x) (hy : 0 < y) (θ : ℝ) :
    radius x y θ ^ 2 = y ^ 2 + (x ^ 2 - y ^ 2) * Real.sin θ ^ 2 :=
  Real.sq_sqrt ((sq_nonneg y).trans (sq_le_radicand hxy hy θ))

/-- The derivative of `radius x y` is `(x² - y²) sin θ cos θ / radius x y θ`. -/
lemma hasDerivAt_radius {x y : ℝ} (hxy : y < x) (hy : 0 < y) (θ : ℝ) :
    HasDerivAt (radius x y)
      ((x ^ 2 - y ^ 2) * Real.sin θ * Real.cos θ / radius x y θ) θ := by
  have h := (((Real.hasDerivAt_sin θ).pow 2).const_mul (x ^ 2 - y ^ 2)).const_add (y ^ 2)
  have h2 := h.sqrt ((pow_pos hy 2).trans_le (sq_le_radicand hxy hy θ)).ne'
  convert h2 using 1
  · funext t; simp only [radius, Pi.pow_apply]
  · have := radius_pos hxy hy θ
    simp only [radius, Pi.pow_apply] at this ⊢
    field_simp
    ring

/-- `radius x y` is strictly increasing on `[0, π/2]`. -/
lemma strictMonoOn_radius {x y : ℝ} (hxy : y < x) (hy : 0 < y) :
    StrictMonoOn (radius x y) (Icc 0 (π / 2)) := by
  intro s hs t ht hst
  have hs' : s ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  have ht' : t ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have h1 := Real.strictMonoOn_sin hs' ht' hst
  have h0 : 0 ≤ Real.sin s :=
    Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  have hsq : Real.sin s ^ 2 < Real.sin t ^ 2 := by gcongr
  have hd : 0 < x ^ 2 - y ^ 2 := by nlinarith
  unfold radius
  apply Real.sqrt_lt_sqrt (sq_le_radicand hxy hy s |>.trans' (sq_nonneg y))
  nlinarith

/-- `radius x y` maps `(0, π/2)` onto `(y, x)`. -/
lemma image_radius {x y : ℝ} (hxy : y < x) (hy : 0 < y) :
    radius x y '' Ioo 0 (π / 2) = Ioo y x := by
  have h0 : radius x y 0 = y := by simp [radius, Real.sqrt_sq hy.le]
  have h1 : radius x y (π / 2) = x := by
    simp [radius, Real.sqrt_sq (hy.trans hxy).le]
  have hmono := strictMonoOn_radius hxy hy
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  apply Subset.antisymm
  · rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨h0.symm.trans_lt (hmono ⟨le_rfl, hpi⟩ (Ioo_subset_Icc_self hθ) hθ.1),
      (hmono (Ioo_subset_Icc_self hθ) ⟨hpi, le_rfl⟩ hθ.2).trans_eq h1⟩
  · have := intermediate_value_Ioo hpi
      (fun θ _ => (hasDerivAt_radius hxy hy θ).continuousAt.continuousWithinAt)
    rwa [h0, h1] at this

/-- `radius x y` is continuous. -/
lemma continuous_radius {x y : ℝ} (hxy : y < x) (hy : 0 < y) : Continuous (radius x y) :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_radius hxy hy θ).continuousAt

/-- The primitive behind `integral_inv_radius_cube`:
`(sin θ cos θ / t(θ))' = (x²y² t(θ)⁻³ - t(θ))/(x² - y²)`. -/
lemma hasDerivAt_sin_mul_cos_div_radius {x y : ℝ} (hxy : y < x) (hy : 0 < y) (θ : ℝ) :
    HasDerivAt (fun θ => Real.sin θ * Real.cos θ / radius x y θ)
      ((x ^ 2 * y ^ 2 * (radius x y θ ^ 3)⁻¹ - radius x y θ) / (x ^ 2 - y ^ 2)) θ := by
  have h := ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).div (hasDerivAt_radius hxy hy θ)
    (radius_pos hxy hy θ).ne'
  convert h using 1
  have hr := radius_pos hxy hy θ
  have hr2 := radius_sq hxy hy θ
  have hd : x ^ 2 - y ^ 2 ≠ 0 := by nlinarith
  have hcs := Real.sin_sq_add_cos_sq θ
  simp only [Pi.mul_apply]
  field_simp
  linear_combination (-Real.cos θ ^ 2 * x ^ 2 + Real.cos θ ^ 2 * y ^ 2 - radius x y θ ^ 2 - y ^ 2) *
    hr2 - y ^ 2 * (x ^ 2 - y ^ 2) * hcs

/-- `∫₀^{π/2} t(θ)⁻³ dθ = (x²y²)⁻¹ ∫₀^{π/2} t(θ) dθ`. -/
lemma integral_inv_radius_cube {x y : ℝ} (hxy : y < x) (hy : 0 < y) :
    ∫ θ in Ioo 0 (π / 2), (radius x y θ ^ 3)⁻¹ =
      (x ^ 2 * y ^ 2)⁻¹ * ∫ θ in Ioo 0 (π / 2), radius x y θ := by
  have hc := continuous_radius hxy hy
  have hc3 : Continuous fun θ => (radius x y θ ^ 3)⁻¹ :=
    (hc.pow 3).inv₀ fun θ => (pow_pos (radius_pos hxy hy θ) 3).ne'
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hd : x ^ 2 - y ^ 2 ≠ 0 := by nlinarith
  have hxy0 : x ^ 2 * y ^ 2 ≠ 0 := by have := hy.trans hxy; positivity
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hasDerivAt_sin_mul_cos_div_radius hxy hy θ)
    ((((hc3.const_mul (x ^ 2 * y ^ 2)).sub hc).div_const (x ^ 2 - y ^ 2)).intervalIntegrable
      0 (π / 2))
  simp only [Real.sin_zero, Real.cos_pi_div_two, zero_mul, mul_zero, zero_div, sub_zero] at hF
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    ((hc3.const_mul _).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, div_eq_zero_iff, sub_eq_zero] at hF
  rcases hF with hF | hF
  · rw [intervalIntegral.integral_of_le hpi, intervalIntegral.integral_of_le hpi,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hF
    rw [← hF, ← mul_assoc, inv_mul_cancel₀ hxy0, one_mul]
  · exact absurd hF hd

/-- The change of variables `t = radius x y θ` on `(0, π/2)`. -/
lemma integral_Ioo_eq_integral_radius {x y : ℝ} (hxy : y < x) (hy : 0 < y) (g : ℝ → ℝ) :
    ∫ t in Ioo y x, g t = ∫ θ in Ioo 0 (π / 2),
      |(x ^ 2 - y ^ 2) * Real.sin θ * Real.cos θ / radius x y θ| • g (radius x y θ) := by
  rw [← image_radius hxy hy]
  exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ _ => (hasDerivAt_radius hxy hy θ).hasDerivWithinAt)
    ((strictMonoOn_radius hxy hy).injOn.mono Ioo_subset_Icc_self) g

/-- With `Q₁(y) = Q₂(x) = 0`, `√(Q₁(t(θ)) Q₂(t(θ))) = √(-b₁b₂) (x² - y²) sin θ cos θ`. -/
lemma sqrt_prod_radius {b₁ b₂ x y θ : ℝ} (hxy : y < x) (hy : 0 < y) (hb : 0 < -(b₁ * b₂))
    (hθ : θ ∈ Ioo 0 (π / 2)) :
    √((-(b₁ * y ^ 2) + b₁ * radius x y θ ^ 2) * (-(b₂ * x ^ 2) + b₂ * radius x y θ ^ 2)) =
      √(-(b₁ * b₂)) * ((x ^ 2 - y ^ 2) * Real.sin θ * Real.cos θ) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hd : 0 < x ^ 2 - y ^ 2 := by nlinarith
  rw [← Real.sqrt_sq (by positivity : 0 ≤ √(-(b₁ * b₂)) * ((x ^ 2 - y ^ 2) * Real.sin θ *
    Real.cos θ))]
  congr 1
  rw [mul_pow, Real.sq_sqrt hb.le, radius_sq hxy hy]
  linear_combination (b₁ * b₂ * (x ^ 2 - y ^ 2) ^ 2 * Real.sin θ ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The first degenerate integral, `∫_y^x t² dt / √(Q₁Q₂) = (-b₁b₂)^{-1/2} ∫₀^{π/2} t(θ) dθ`. -/
lemma integral_sq_div_sqrt {b₁ b₂ x y : ℝ} (hxy : y < x) (hy : 0 < y) (hb : 0 < -(b₁ * b₂)) :
    ∫ t in Ioo y x, t ^ 2 / √((-(b₁ * y ^ 2) + b₁ * t ^ 2) * (-(b₂ * x ^ 2) + b₂ * t ^ 2)) =
      (√(-(b₁ * b₂)))⁻¹ * ∫ θ in Ioo 0 (π / 2), radius x y θ := by
  rw [integral_Ioo_eq_integral_radius hxy hy, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hd : 0 < x ^ 2 - y ^ 2 := by nlinarith
  have hr := radius_pos hxy hy θ
  simp only [sqrt_prod_radius hxy hy hb hθ, smul_eq_mul]
  rw [abs_of_pos (by positivity)]
  field_simp

/-- The second degenerate integral,
`∫_y^x dt / (t² √(Q₁Q₂)) = (-b₁b₂)^{-1/2} (x²y²)⁻¹ ∫₀^{π/2} t(θ) dθ`. -/
lemma integral_inv_sq_mul_sqrt {b₁ b₂ x y : ℝ} (hxy : y < x) (hy : 0 < y)
    (hb : 0 < -(b₁ * b₂)) :
    ∫ t in Ioo y x, 1 / (t ^ 2 * √((-(b₁ * y ^ 2) + b₁ * t ^ 2) * (-(b₂ * x ^ 2) + b₂ * t ^ 2))) =
      (√(-(b₁ * b₂)))⁻¹ * ((x ^ 2 * y ^ 2)⁻¹ * ∫ θ in Ioo 0 (π / 2), radius x y θ) := by
  rw [← integral_inv_radius_cube hxy hy, integral_Ioo_eq_integral_radius hxy hy,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hd : 0 < x ^ 2 - y ^ 2 := by nlinarith
  have hr := radius_pos hxy hy θ
  simp only [sqrt_prod_radius hxy hy hb hθ, smul_eq_mul]
  rw [abs_of_pos (by positivity)]
  field_simp

/-- `R_G(a₁b₂, a₂b₁, 0) = (1/2) √(-b₁b₂) ∫₀^{π/2} t(θ) dθ` when `Q₁(y) = Q₂(x) = 0`
(DLMF 19.23.2). -/
lemma symmetricEllipticRG_eq_integral_radius {b₁ b₂ x y : ℝ} (hxy : y < x) (hy : 0 < y)
    (hb : 0 < -(b₁ * b₂)) :
    symmetricEllipticRG (-(b₁ * y ^ 2) * b₂ : ℝ) (-(b₂ * x ^ 2) * b₁ : ℝ) 0 =
      1 / 2 * ((√(-(b₁ * b₂)) * ∫ θ in Ioo 0 (π / 2), radius x y θ : ℝ) : ℂ) := by
  have hx := hy.trans hxy
  rw [symmetricEllipticRG_comm_right, symmetricEllipticRG_comm_left,
    symmetricEllipticRG_zero_eq_integral_trig (by rw [ofReal_re]; nlinarith [pow_pos hy 2])
      (by rw [ofReal_re]; nlinarith [pow_pos hx 2])]
  have e : ∀ θ : ℝ, ((((-(b₁ * y ^ 2) * b₂ : ℝ) : ℂ) * (Real.cos θ : ℂ) ^ 2 +
      ((-(b₂ * x ^ 2) * b₁ : ℝ) : ℂ) * (Real.sin θ : ℂ) ^ 2) ^ (1 / 2 : ℂ)) =
      ((√(-(b₁ * b₂)) * radius x y θ : ℝ) : ℂ) := fun θ => by
    have hreal : (-(b₁ * y ^ 2) * b₂) * Real.cos θ ^ 2 + (-(b₂ * x ^ 2) * b₁) * Real.sin θ ^ 2 =
        (-(b₁ * b₂)) * (y ^ 2 + (x ^ 2 - y ^ 2) * Real.sin θ ^ 2) := by
      linear_combination (-(b₁ * b₂) * y ^ 2) * Real.cos_sq_add_sin_sq θ
    rw [show (((-(b₁ * y ^ 2) * b₂ : ℝ) : ℂ) * (Real.cos θ : ℂ) ^ 2 +
        ((-(b₂ * x ^ 2) * b₁ : ℝ) : ℂ) * (Real.sin θ : ℂ) ^ 2) =
        (((-(b₁ * y ^ 2) * b₂) * Real.cos θ ^ 2 + (-(b₂ * x ^ 2) * b₁) * Real.sin θ ^ 2 : ℝ) :
          ℂ) by push_cast; ring, hreal,
      Carlson.ofReal_cpow_half (mul_nonneg hb.le ((sq_nonneg y).trans (sq_le_radicand hxy hy θ))),
      Real.sqrt_mul hb.le, radius]
  simp only [e]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo, integral_const_mul]

/-- The degenerate case of (19.29.20), (19.29.21) when `Q₁(y) = 0` and `Q₂(x) = 0`. -/
lemma quadratic_degenerate_of_left_right {a₁ b₁ a₂ b₂ x y : ℝ} (hy : 0 < y) (hxy : y < x)
    (ha₁ : a₁ + b₁ * y ^ 2 = 0) (ha₂ : a₂ + b₂ * x ^ 2 = 0) (hb : 0 < -(b₁ * b₂)) :
    ((∫ t in Ioo y x, t ^ 2 / √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2)) : ℝ) : ℂ) =
        -2 / (b₁ * b₂) * symmetricEllipticRG (a₁ * b₂ : ℝ) (a₂ * b₁ : ℝ) 0 ∧
      ((∫ t in Ioo y x, 1 / (t ^ 2 * √((a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2))) : ℝ) : ℂ) =
        -2 / (a₁ * a₂) * symmetricEllipticRG (a₁ * b₂ : ℝ) (a₂ * b₁ : ℝ) 0 := by
  obtain rfl : a₁ = -(b₁ * y ^ 2) := by linarith
  obtain rfl : a₂ = -(b₂ * x ^ 2) := by linarith
  rw [integral_sq_div_sqrt hxy hy hb, integral_inv_sq_mul_sqrt hxy hy hb,
    symmetricEllipticRG_eq_integral_radius hxy hy hb]
  have hl := Real.sqrt_pos.mpr hb
  have hl2 := Real.sq_sqrt hb.le
  have hx := hy.trans hxy
  have hb1 : b₁ ≠ 0 := by rintro rfl; simp at hb
  have hb2 : b₂ ≠ 0 := by rintro rfl; simp at hb
  have hl2c : ((√(-(b₁ * b₂)) : ℝ) : ℂ) ^ 2 = -((b₁ : ℂ) * b₂) := by exact_mod_cast hl2
  have hb1' : (b₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb1
  have hb2' : (b₂ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb2
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  constructor
  · push_cast
    field_simp
    rw [hl2c]
    field_simp
  · push_cast
    field_simp
    rw [hl2c]
    field_simp

end SymmetricReduction.Degenerate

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
  have ht₀ : (x + y) / 2 ∈ Ioo y x := ⟨by linarith, by linarith⟩
  obtain ⟨q₁, q₂⟩ := hQ _ ht₀
  have hd₁ : y ^ 2 < ((x + y) / 2) ^ 2 := by nlinarith
  have hd₂ : ((x + y) / 2) ^ 2 < x ^ 2 := by nlinarith
  rcases mul_eq_zero.mp hy0 with h1 | h1
  · have h2 : a₂ + b₂ * x ^ 2 = 0 := (mul_eq_zero.mp hx0).resolve_left fun h => by
      apply hb; have : b₁ * (x ^ 2 - y ^ 2) = 0 := by linarith
      simp [show x ^ 2 - y ^ 2 ≠ 0 by nlinarith] at this; simp [this]
    have hb₁ : 0 < b₁ := by nlinarith
    have hb₂ : b₂ < 0 := by nlinarith
    exact Degenerate.quadratic_degenerate_of_left_right hy hxy h1 h2
      (by nlinarith [mul_neg_of_pos_of_neg hb₁ hb₂])
  · have h2 : a₁ + b₁ * x ^ 2 = 0 := (mul_eq_zero.mp hx0).resolve_right fun h => by
      apply hb; have : b₂ * (x ^ 2 - y ^ 2) = 0 := by linarith
      simp [show x ^ 2 - y ^ 2 ≠ 0 by nlinarith] at this; simp [this]
    have hb₂ : 0 < b₂ := by nlinarith
    have hb₁ : b₁ < 0 := by nlinarith
    obtain ⟨H₁, H₂⟩ := Degenerate.quadratic_degenerate_of_left_right (a₁ := a₂) (b₁ := b₂)
      (a₂ := a₁) (b₂ := b₁) hy hxy h1 h2 (by nlinarith [mul_neg_of_pos_of_neg hb₂ hb₁])
    have e : ∀ t : ℝ, (a₂ + b₂ * t ^ 2) * (a₁ + b₁ * t ^ 2) =
        (a₁ + b₁ * t ^ 2) * (a₂ + b₂ * t ^ 2) := fun t => mul_comm _ _
    simp only [e] at H₁ H₂
    rw [symmetricEllipticRG_comm_left] at H₁ H₂
    exact ⟨by rw [H₁]; ring, by rw [H₂]; ring⟩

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

namespace SymmetricReduction.TwoQuadratics

/-- `a ↦ U(a, x)` is continuous at `a = y < x`. -/
lemma continuousAt_endpointU_left (f₁ g₁ h₁ f₂ g₂ h₂ : ℝ) {x y : ℝ} (hxy : y < x) :
    ContinuousAt (fun a => endpointU f₁ g₁ h₁ f₂ g₂ h₂ a x) y := by
  have hS : ∀ f g h : ℝ, Continuous fun a => endpointS f g h x a := fun f g h => by
    unfold endpointS; fun_prop
  exact ((hS f₁ g₁ h₁).mul (hS f₂ g₂ h₂)).continuousAt.div
    ((continuous_const.sub continuous_id).pow 2).continuousAt
    (pow_ne_zero 2 (sub_ne_zero.mpr hxy.ne'))

/-- Monotonicity of `U(a, x)` in the base point: for `y < a' < a < x` and both quadratics
positive on `(y, x)`, with the integrand integrable there, `U(a', x) ≤ U(a, x)`. -/
lemma endpointU_le_endpointU {f₁ g₁ h₁ f₂ g₂ h₂ x y a a' : ℝ} (hya' : y < a') (ha'a : a' < a)
    (hax : a < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < f₁ + g₁ * t + h₁ * t ^ 2 ∧ 0 < f₂ + g₂ * t + h₂ * t ^ 2)
    (hint : IntegrableOn
      (fun t => 1 / √((f₁ + g₁ * t + h₁ * t ^ 2) * (f₂ + g₂ * t + h₂ * t ^ 2))) (Ioo y x)) :
    endpointU f₁ g₁ h₁ f₂ g₂ h₂ a' x ≤ endpointU f₁ g₁ h₁ f₂ g₂ h₂ a x := by
  set F := fun t => 1 / √((f₁ + g₁ * t + h₁ * t ^ 2) * (f₂ + g₂ * t + h₂ * t ^ 2))
  obtain ⟨-, hi, he⟩ := integral_eq_integral_endpointCubic hax
    (fun s hs => hQ s ⟨hya'.trans (ha'a.trans_le hs.1), hs.2⟩)
  obtain ⟨-, -, he'⟩ := integral_eq_integral_endpointCubic (ha'a.trans hax)
    (fun s hs => hQ s ⟨hya'.trans_le hs.1, hs.2⟩)
  refine le_of_not_gt fun hlt => ?_
  have hGi := hi.mp (hint.mono_set (Ioo_subset_Ioo_left (hya'.trans ha'a).le))
  have h1 : ∫ v in Ioi (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a' x),
      2 / √(endpointCubic f₁ g₁ h₁ f₂ g₂ h₂ v) ≤
      ∫ v in Ioi (endpointU f₁ g₁ h₁ f₂ g₂ h₂ a x), 2 / √(endpointCubic f₁ g₁ h₁ f₂ g₂ h₂ v) :=
    setIntegral_mono_set hGi
      (ae_of_all _ fun v => div_nonneg zero_le_two (Real.sqrt_nonneg _))
      (Eventually.of_forall (Ioi_subset_Ioi hlt.le))
  have hsplit : ∫ t in Ioo a' x, F t = (∫ t in Ioc a' a, F t) + ∫ t in Ioo a x, F t := by
    rw [← Ioc_union_Ioo_eq_Ioo ha'a.le hax,
      setIntegral_union (Ioc_disjoint_Ioi_same.mono_right Ioo_subset_Ioi_self) measurableSet_Ioo
        (hint.mono_set fun t (ht : t ∈ Ioc a' a) => ⟨hya'.trans ht.1, ht.2.trans_lt hax⟩)
      (hint.mono_set (Ioo_subset_Ioo_left (hya'.trans ha'a).le))]
  have hpos : 0 < ∫ t in Ioc a' a, F t := by
    rw [← intervalIntegral.integral_of_le ha'a.le]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) ha'a
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha'a.le]
      exact hint.mono_set fun t ht => ⟨hya'.trans ht.1, ht.2.trans_lt hax⟩
    · obtain ⟨q1, q2⟩ := hQ t ⟨hya'.trans ht.1, ht.2.trans hax⟩
      exact div_pos one_pos (Real.sqrt_pos.mpr (mul_pos q1 q2))
  have : (∫ t in Ioo a' x, F t) = (∫ t in Ioo a x, F t) + ∫ t in Ioc a' a, F t := by
    rw [hsplit]; ring
  linarith

end SymmetricReduction.TwoQuadratics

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
  set F := fun t => 1 / √((f₁ + g₁ * t + h₁ * t ^ 2) * (f₂ + g₂ * t + h₂ * t ^ 2))
  set G := fun v => 2 / √(TwoQuadratics.endpointCubic f₁ g₁ h₁ f₂ g₂ h₂ v)
  have hF0 : ∀ t, 0 ≤ F t := fun t => div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hG0 : ∀ v, 0 ≤ G v := fun v => div_nonneg zero_le_two (Real.sqrt_nonneg _)
  -- the exhausting base points `a n ↓ y`
  set a : ℕ → ℝ := fun n => y + (x - y) / ((n : ℝ) + 2) with ha_def
  have hya : ∀ n, y < a n := fun n => by
    have : 0 < x - y := sub_pos.mpr hxy
    simp only [ha_def]; have : 0 < (x - y) / ((n : ℝ) + 2) := by positivity
    linarith
  have hax : ∀ n, a n < x := fun n => by
    simp only [ha_def]
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have : (x - y) / ((n : ℝ) + 2) < x - y :=
      div_lt_self (sub_pos.mpr hxy) h2
    linarith
  have hanti_a : StrictAnti a := fun n m hnm => by
    simp only [ha_def, add_lt_add_iff_left]
    exact div_lt_div_of_pos_left (sub_pos.mpr hxy) (by positivity)
      (by exact_mod_cast (by omega : n + 2 < m + 2))
  have ha_lim : Tendsto a atTop (𝓝 y) := by
    have := (tendsto_const_nhds (x := x - y)).div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa using this.const_add y
  have hcore := fun n => TwoQuadratics.integral_eq_integral_endpointCubic (hax n)
    (fun s hs => hQ s ⟨(hya n).trans_le hs.1, hs.2⟩)
  set u : ℕ → ℝ := fun n => TwoQuadratics.endpointU f₁ g₁ h₁ f₂ g₂ h₂ (a n) x
  set U₀ := TwoQuadratics.endpointU f₁ g₁ h₁ f₂ g₂ h₂ y x
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n =>
    TwoQuadratics.endpointU_le_endpointU (hya (n + 1)) (hanti_a (Nat.lt_succ_self n)) (hax n)
      hQ hint
  have hu_lim : Tendsto u atTop (𝓝 U₀) :=
    (TwoQuadratics.continuousAt_endpointU_left f₁ g₁ h₁ f₂ g₂ h₂ hxy).tendsto.comp ha_lim
  have hu_ge : ∀ n, U₀ ≤ u n := fun n => hu_anti.le_of_tendsto hu_lim n
  -- `c > 0` on `(U₀, ∞)`
  have hc : ∀ v ∈ Ioi U₀, 0 < TwoQuadratics.endpointCubic f₁ g₁ h₁ f₂ g₂ h₂ v := by
    intro v hv
    obtain ⟨n, hn⟩ := (hu_lim.eventually (gt_mem_nhds hv)).exists
    exact (hcore n).1 v hn
  -- the two limits
  have hrrG : ∀ n, (volume.restrict (Ioi U₀)).restrict (Ioi (u n)) = volume.restrict (Ioi (u n)) :=
    fun n => by
      rw [Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi (hu_ge n))]
  have hrrF : ∀ n, (volume.restrict (Ioo y x)).restrict (Ioo (a n) x) =
      volume.restrict (Ioo (a n) x) := fun n => by
    rw [Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_left (hya n).le)]
  have hcovG : AECover (volume.restrict (Ioi U₀)) atTop fun n => Ioi (u n) :=
    aecover_Ioi_of_Ioi hu_lim
  have hcovF : AECover (volume.restrict (Ioo y x)) atTop fun n => Ioo (a n) x :=
    aecover_Ioo_of_Ioo ha_lim tendsto_const_nhds
  have hGn : ∀ n, IntegrableOn G (Ioi (u n)) := fun n =>
    (hcore n).2.1.mp (hint.mono_set (Ioo_subset_Ioo_left (hya n).le))
  have heqn : ∀ n, ∫ t in Ioo (a n) x, F t = ∫ v in Ioi (u n), G v := fun n => (hcore n).2.2
  have hGint : IntegrableOn G (Ioi U₀) := by
    refine hcovG.integrable_of_integral_norm_bounded (∫ t in Ioo y x, F t) (fun n => ?_) ?_
    · rw [IntegrableOn, hrrG]; exact hGn n
    · refine Eventually.of_forall fun n => ?_
      rw [hrrG]
      simp only [Real.norm_eq_abs, abs_of_nonneg (hG0 _)]
      rw [← heqn n]
      exact setIntegral_mono_set hint (ae_of_all _ fun t => hF0 t)
        (Eventually.of_forall (Ioo_subset_Ioo_left (hya n).le))
  have hlimG := hcovG.integral_tendsto_of_countably_generated hGint
  have hlimF := hcovF.integral_tendsto_of_countably_generated hint
  simp only [hrrG] at hlimG
  simp only [hrrF] at hlimF
  have hEq : ∫ t in Ioo y x, F t = ∫ v in Ioi U₀, G v :=
    tendsto_nhds_unique hlimF (hlimG.congr fun n => (heqn n).symm)
  -- identify the right side
  unfold quadraticRF
  have hc' : ∀ v ∈ Ioi U₀, 0 < v * (v ^ 2 + 2 * quadraticD f₁ g₁ h₁ f₂ g₂ h₂ * v +
      quadraticD f₁ g₁ h₁ f₁ g₁ h₁ * quadraticD f₂ g₂ h₂ f₂ g₂ h₂) := hc
  have hU : quadraticS f₁ g₁ h₁ x y * quadraticS f₂ g₂ h₂ x y / (x - y) ^ 2 = U₀ := rfl
  rw [hU, TwoQuadratics.symmetricEllipticRF_eq_integral_cubic hc', hEq]
  rfl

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

/-- The integrand `(t³ - a³)^{-1/2}` of (19.29.28) is integrable on `(y, x)` for
`0 ≤ a ≤ y`, `0 < y < x` (an inverse square-root singularity at `t = a = y` at worst). -/
theorem SymmetricReduction.integrableOn_inv_sqrt_cube_difference {a x y : ℝ} (ha : 0 ≤ a)
    (hay : a ≤ y) (hy : 0 < y) (hxy : y < x) :
    IntegrableOn (fun t => 1 / √((-a + 1 * t) * (a ^ 2 + a * t + 1 * t ^ 2))) (Ioo y x) := by
  have h1 : IntegrableOn (fun t : ℝ => y⁻¹ * (t - a) ^ (-(1 / 2) : ℝ)) (Ioo y x) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := y - a) (b := x - a)
      (r := -(1 / 2)) (by norm_num)).comp_sub_right a
    simp only [sub_add_cancel] at h
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy.le).mp h).mono_set
      Ioo_subset_Ioc_self |>.const_mul _
  refine h1.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_)
  have hta : 0 < t - a := by linarith [ht.1]
  have ht0 : 0 < t := hy.trans ht.1
  have hq : y ^ 2 ≤ a ^ 2 + a * t + 1 * t ^ 2 := by
    nlinarith [mul_nonneg ha ht0.le, sq_nonneg a, ht.1]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg hta.le,
    ← Real.sqrt_eq_rpow, show -a + 1 * t = t - a by ring, Real.sqrt_mul hta.le, one_div,
    mul_inv, mul_comm]
  gcongr
  calc y = √(y ^ 2) := (Real.sqrt_sq hy.le).symm
    _ ≤ _ := Real.sqrt_le_sqrt hq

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
  have hQ : ∀ t ∈ Ioo y x, 0 < -a + 1 * t ∧ 0 < a ^ 2 + a * t + 1 * t ^ 2 := fun t ht => by
    have ht0 : 0 < t := hy.trans ht.1
    exact ⟨by linarith [ht.1], by nlinarith [mul_pos ht0 ht0, mul_nonneg ha ht0.le, sq_nonneg a]⟩
  have H := SymmetricReduction.linear_quadratic (a₁ := -a) (b₁ := 1) (f₂ := a ^ 2) (g₂ := a)
    (h₂ := 1) hxy hQ (integrableOn_inv_sqrt_cube_difference ha hay hy hxy)
  have e : ∀ t : ℝ, t ^ 3 - a ^ 3 = (-a + 1 * t) * (a ^ 2 + a * t + 1 * t ^ 2) :=
    fun t => by ring
  simp only [e]
  rw [H]
  have h12 : (2 * -a * 1 - 1 * a) ^ 2 - -1 ^ 2 * quadraticD (a ^ 2) a 1 (a ^ 2) a 1 =
      (2 * √3 * a) ^ 2 := by
    unfold quadraticD
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hs : ((((2 * -a * 1 - 1 * a) ^ 2 - -1 ^ 2 * quadraticD (a ^ 2) a 1 (a ^ 2) a 1 : ℝ) :
      ℂ)) ^ (1 / 2 : ℂ) = ((2 * √3 * a : ℝ) : ℂ) := by
    rw [h12, Carlson.ofReal_cpow_half (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have e₁ : ∀ t : ℝ, -a + 1 * t = t - a := fun t => by ring
  have e₂ : ∀ t : ℝ, a ^ 2 + a * t + 1 * t ^ 2 = t ^ 2 + a * t + a ^ 2 := fun t => by ring
  simp only [quadraticRF, quadraticS, hs, e₁, e₂]
  push_cast
  ring_nf

/-- DLMF 19.29.31: `(x - y)² U = (√Q(x²) + √Q(y²))² - h (x² - y²)²`, `Q(s) = f + g s + h s²`. -/
@[expose,
  dlmf 19.29.E31]
def SymmetricReduction.biquadraticU (f g h x y : ℝ) : ℝ :=
  ((√(f + g * x ^ 2 + h * x ^ 4) + √(f + g * y ^ 2 + h * y ^ 4)) ^ 2 -
    h * (x ^ 2 - y ^ 2) ^ 2) / (x - y) ^ 2

/-- The square root `√(4c) = 2√c` (principal complex square roots) for every real `c`. -/
private lemma cpow_half_four_mul (c : ℝ) :
    ((4 * c : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 2 * ((c : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
  have h4 : ((4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 2 := by
    rw [Carlson.ofReal_cpow_half (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  rw [ofReal_mul, mul_cpow (by simpa using arg_mem_Ioc (c : ℂ)), h4]

/-- DLMF 19.29.30 for `0 ≤ y`, by the substitution `s = t²`, which turns the integral into
`(1/2) ∫_{y²}^{x²} ds / √(s Q(s))`, an instance of (19.29.27). -/
private lemma biquadratic_of_nonneg {f g h x y : ℝ} (hy : 0 ≤ y) (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < f + g * t ^ 2 + h * t ^ 4)
    (hint : IntegrableOn (fun t => 1 / √(f + g * t ^ 2 + h * t ^ 4)) (Ioo y x)) :
    ((∫ t in Ioo y x, 1 / √(f + g * t ^ 2 + h * t ^ 4) : ℝ) : ℂ) =
      2 * symmetricEllipticRF (biquadraticU f g h x y : ℝ)
        ((biquadraticU f g h x y - g : ℝ) + 2 * ((f * h : ℝ) : ℂ) ^ (1 / 2 : ℂ))
        ((biquadraticU f g h x y - g : ℝ) - 2 * ((f * h : ℝ) : ℂ) ^ (1 / 2 : ℂ)) := by
  set G : ℝ → ℝ := fun s => 1 / √((0 + 1 * s) * (f + g * s + h * s ^ 2)) with hG
  have hx : 0 < x := hy.trans_lt hxy
  have hsq : ∀ s ∈ Ioo (y ^ 2) (x ^ 2), √s ∈ Ioo y x := fun s hs => by
    have hs0 : 0 < s := (sq_nonneg y).trans_lt hs.1
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq hy]; exact Real.sqrt_lt_sqrt (sq_nonneg y) hs.1
    · rw [← Real.sqrt_sq hx.le]; exact Real.sqrt_lt_sqrt hs0.le hs.2
  have himg : (fun t : ℝ => t ^ 2) '' Ioo y x = Ioo (y ^ 2) (x ^ 2) := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨pow_lt_pow_left₀ ht.1 hy two_ne_zero,
        pow_lt_pow_left₀ ht.2 (hy.trans ht.1.le) two_ne_zero⟩
    · intro hs
      exact ⟨√s, hsq s hs, Real.sq_sqrt ((sq_nonneg y).trans hs.1.le)⟩
  have hder : ∀ t ∈ Ioo y x, HasDerivWithinAt (fun t : ℝ => t ^ 2) (2 * t) (Ioo y x) t :=
    fun t _ => by simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => t ^ 2) (Ioo y x) := fun s hs t ht hst =>
    (pow_left_inj₀ (hy.trans hs.1.le) (hy.trans ht.1.le) two_ne_zero).mp hst
  have hpt : ∀ t ∈ Ioo y x, |2 * t| • G (t ^ 2) = 2 * (1 / √(f + g * t ^ 2 + h * t ^ 4)) := by
    intro t ht
    have ht0 : 0 < t := hy.trans_lt ht.1
    have e4 : (t ^ 2) ^ 2 = t ^ 4 := by ring
    simp only [hG, smul_eq_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * t), zero_add, one_mul,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le, e4]
    field_simp
  have hint' : IntegrableOn G (Ioo (y ^ 2) (x ^ 2)) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder hinj]
    exact IntegrableOn.congr_fun (hint.const_mul 2) (fun t ht => (hpt t ht).symm)
      measurableSet_Ioo
  have hQ' : ∀ s ∈ Ioo (y ^ 2) (x ^ 2), 0 < 0 + 1 * s ∧ 0 < f + g * s + h * s ^ 2 := by
    intro s hs
    have hs0 : 0 < s := (sq_nonneg y).trans_lt hs.1
    refine ⟨by linarith, ?_⟩
    have := hQ (√s) (hsq s hs)
    rwa [show √s ^ 4 = (√s ^ 2) ^ 2 by ring, Real.sq_sqrt hs0.le] at this
  have H := SymmetricReduction.linear_quadratic (a₁ := 0) (b₁ := 1) (f₂ := f) (g₂ := g)
    (h₂ := h) (pow_lt_pow_left₀ hxy hy two_ne_zero) hQ' hint'
  have hI : ∫ s in Ioo (y ^ 2) (x ^ 2), G s =
      2 * ∫ t in Ioo y x, 1 / √(f + g * t ^ 2 + h * t ^ 4) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo hpt
  rw [hI] at H
  have hI2 : ((∫ t in Ioo y x, 1 / √(f + g * t ^ 2 + h * t ^ 4) : ℝ) : ℂ) =
      quadraticRF ((√(0 + 1 * x ^ 2) + √(0 + 1 * y ^ 2)) ^ 2) (quadraticS f g h (x ^ 2) (y ^ 2))
        (-1 ^ 2) (2 * 0 * h - 1 * g) (quadraticD f g h f g h) (x ^ 2) (y ^ 2) / 2 := by
    rw [← H]; push_cast; ring
  have hA : (√(0 + 1 * x ^ 2) + √(0 + 1 * y ^ 2)) ^ 2 * quadraticS f g h (x ^ 2) (y ^ 2) /
      (x ^ 2 - y ^ 2) ^ 2 = biquadraticU f g h x y := by
    have h1 : x - y ≠ 0 := sub_ne_zero.mpr hxy.ne'
    have h2 : x + y ≠ 0 := by positivity
    simp only [quadraticS, biquadraticU, zero_add, one_mul, Real.sqrt_sq hx.le, Real.sqrt_sq hy,
      show (x ^ 2) ^ 2 = x ^ 4 by ring, show (y ^ 2) ^ 2 = y ^ 4 by ring,
      show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring]
    field_simp
  have hD : (2 * 0 * h - 1 * g) ^ 2 - -1 ^ 2 * quadraticD f g h f g h = 4 * (f * h) := by
    unfold quadraticD; ring
  rw [hI2, quadraticRF, hA, hD, cpow_half_four_mul,
    show biquadraticU f g h x y + (2 * 0 * h - 1 * g) = biquadraticU f g h x y - g by ring]
  ring

/-- DLMF 19.29.30 for `x ≤ 0`, from the case `0 ≤ y` by the reflection `t ↦ -t`. -/
private lemma biquadratic_of_nonpos {f g h x y : ℝ} (hx : x ≤ 0) (hxy : y < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < f + g * t ^ 2 + h * t ^ 4)
    (hint : IntegrableOn (fun t => 1 / √(f + g * t ^ 2 + h * t ^ 4)) (Ioo y x)) :
    ((∫ t in Ioo y x, 1 / √(f + g * t ^ 2 + h * t ^ 4) : ℝ) : ℂ) =
      2 * symmetricEllipticRF (biquadraticU f g h x y : ℝ)
        ((biquadraticU f g h x y - g : ℝ) + 2 * ((f * h : ℝ) : ℂ) ^ (1 / 2 : ℂ))
        ((biquadraticU f g h x y - g : ℝ) - 2 * ((f * h : ℝ) : ℂ) ^ (1 / 2 : ℂ)) := by
  have himg : (fun t : ℝ => -t) '' Ioo (-x) (-y) = Ioo y x := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · intro hs
      exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, neg_neg s⟩
  have hder : ∀ t ∈ Ioo (-x) (-y), HasDerivWithinAt (fun t : ℝ => -t) (-1) (Ioo (-x) (-y)) t :=
    fun t _ => (hasDerivAt_neg t).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => -t) (Ioo (-x) (-y)) := fun s _ t _ hst => neg_inj.mp hst
  have e : ∀ t : ℝ, |(-1 : ℝ)| • (1 / √(f + g * (-t) ^ 2 + h * (-t) ^ 4)) =
      1 / √(f + g * t ^ 2 + h * t ^ 4) := fun t => by
    rw [show (-t) ^ 2 = t ^ 2 by ring, show (-t) ^ 4 = t ^ 4 by ring]; simp
  have hint' := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder hinj
    (fun t => 1 / √(f + g * t ^ 2 + h * t ^ 4))).mp (by rwa [himg])
  simp only [e] at hint'
  have hQ' : ∀ t ∈ Ioo (-x) (-y), 0 < f + g * t ^ 2 + h * t ^ 4 := fun t ht => by
    have := hQ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rwa [show (-t) ^ 2 = t ^ 2 by ring, show (-t) ^ 4 = t ^ 4 by ring] at this
  have H := biquadratic_of_nonneg (neg_nonneg.mpr hx) (neg_lt_neg hxy) hQ' hint'
  have hI := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj
    (fun t => 1 / √(f + g * t ^ 2 + h * t ^ 4))
  simp only [e, himg] at hI
  have hU : biquadraticU f g h (-y) (-x) = biquadraticU f g h x y := by
    unfold biquadraticU; ring_nf
  rw [hI, H, hU]

/-- DLMF 19.29.30 for `y < 0 < x`: a function `f + g t² + h t⁴` monotonic on an interval around
`0` is constant (`g = h = 0`), and both sides equal `(x - y)/√f`. -/
private lemma biquadratic_of_neg_of_pos {f g h x y : ℝ} (hy : y < 0) (hx : 0 < x)
    (hQ : ∀ t ∈ Ioo y x, 0 < f + g * t ^ 2 + h * t ^ 4)
    (hmono : MonotoneOn (fun t => f + g * t ^ 2 + h * t ^ 4) (Ioo y x) ∨
      AntitoneOn (fun t => f + g * t ^ 2 + h * t ^ 4) (Ioo y x)) :
    ((∫ t in Ioo y x, 1 / √(f + g * t ^ 2 + h * t ^ 4) : ℝ) : ℂ) =
      2 * symmetricEllipticRF (biquadraticU f g h x y : ℝ)
        ((biquadraticU f g h x y - g : ℝ) + 2 * ((f * h : ℝ) : ℂ) ^ (1 / 2 : ℂ))
        ((biquadraticU f g h x y - g : ℝ) - 2 * ((f * h : ℝ) : ℂ) ^ (1 / 2 : ℂ)) := by
  set ε := min (-y) x
  have hε0 : 0 < ε := lt_min (by linarith) hx
  have hzero : ∀ t, 0 < t → t < ε → g * t ^ 2 + h * t ^ 4 = 0 := by
    intro t ht0 htε
    have h1 : t ∈ Ioo y x := ⟨by linarith [min_le_left (-y) x], by linarith [min_le_right (-y) x]⟩
    have h2 : -t ∈ Ioo y x :=
      ⟨by linarith [min_le_left (-y) x], by linarith [min_le_right (-y) x]⟩
    have h0 : (0 : ℝ) ∈ Ioo y x := ⟨hy, hx⟩
    rcases hmono with hm | hm
    · have a1 := hm h2 h0 (by linarith)
      have a2 := hm h0 h1 ht0.le
      simp only at a1 a2
      nlinarith
    · have a1 := hm h2 h0 (by linarith)
      have a2 := hm h0 h1 ht0.le
      simp only at a1 a2
      nlinarith
  have z1 := hzero (ε / 2) (by positivity) (by linarith)
  have z2 := hzero (ε / 4) (by positivity) (by linarith)
  have hh : h = 0 := by
    have : h * (ε ^ 4 * 3 / 64) = 0 := by linear_combination z1 - 4 * z2
    exact (mul_eq_zero.mp this).resolve_right (by positivity)
  have hg : g = 0 := by
    subst hh
    have : g * (ε ^ 2 / 4) = 0 := by linear_combination z1
    exact (mul_eq_zero.mp this).resolve_right (by positivity)
  subst hh hg
  have hf : 0 < f := by simpa using hQ 0 ⟨hy, hx⟩
  have hU : biquadraticU f 0 0 x y = (2 * √f / (x - y)) ^ 2 := by
    have : x - y ≠ 0 := by linarith
    unfold biquadraticU
    field_simp
    ring_nf
  have hU0 : 0 < 2 * √f / (x - y) := div_pos (by positivity) (by linarith)
  simp only [zero_mul, add_zero, mul_zero, sub_zero, ofReal_zero,
    zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0)]
  have hmem : (((2 * √f / (x - y)) ^ 2 : ℝ) : ℂ) ∈ slitPlane :=
    ofReal_mem_slitPlane.mpr (by positivity)
  rw [hU, symmetricEllipticRF_eq_carlsonRF hmem hmem hmem, Carlson.carlsonRF_self hmem,
    Carlson.ofReal_cpow_neg_half (sq_pos_of_pos hU0), Real.sqrt_sq hU0.le, setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith)]
  have : √f ≠ 0 := (Real.sqrt_pos.mpr hf).ne'
  rw [smul_eq_mul]
  push_cast
  field_simp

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
  rcases le_or_gt 0 y with hy | hy
  · exact biquadratic_of_nonneg hy hxy hQ hint
  rcases le_or_gt x 0 with hx | hx
  · exact biquadratic_of_nonpos hx hxy hQ hint
  exact biquadratic_of_neg_of_pos hy hx hQ hmono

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
