/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.EllipticIntegrals.SymmetricLanden
public import Carlson.Elliptic.Standard
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.EllipticIntegrals.SymmetricSpecialCasesRD
import Carlson.Elliptic.AGMSecondKind
import DLMF.EllipticIntegrals.SymmetricConnection
import DLMF.EllipticIntegrals.SymmetricBounds
import DLMF.EllipticIntegrals.Basic.SymmetricProperties
import ComplexAnalysis.HalfPlane
public import DLMF.EllipticIntegrals.SymmetricQuadraticComplete

/-!
# Symmetric elliptic integrals: quadratic transformations (DLMF §19.22)

The AGM algorithm for `R_J` (§19.22(ii); `M(a₀, g₀)` is Mathlib's `NNReal.agm`) and the
incomplete transformations (§19.22(iii)). The quadratic transformations of the complete integrals,
Bartky's transformation and the AGM algorithms for `R_F`, `R_G`, `R_D` live in
`DLMF.EllipticIntegrals.SymmetricQuadraticComplete`; `p±` of DLMF 19.22.5 is defined in
`DLMF.EllipticIntegrals.SymmetricLanden`.

## Main definitions

* `agmP`, `agmQJ`: the sequences `pₙ, εₙ, Qₙ` of DLMF 19.22.13.

## Main results

* `agmQ_sign`, `tendsto_agmP`: sign and convergence statements of DLMF 19.22.11, 19.22.13.
* `symmetricEllipticRJ_zero_agm`, `symmetricEllipticRJ_zero_agm_neg`: the AGM algorithm for
  the complete `R_J` (DLMF 19.22.12–19.22.15).
* `symmetricEllipticRF_sq_landen_real`, `symmetricEllipticRF_sq_landen_conj`:
  the incomplete transformation of `R_F` for positive real roots (DLMF 19.22.18).
* `quadraticTransformationP_mul_add_z`: DLMF 19.22.17.
* `symmetricEllipticRC_sq`: DLMF 19.22.22.
* The third-kind and further incomplete transformations (DLMF 19.22.4 and 19.22.18–21)
  are in `DLMF.EllipticIntegrals.SymmetricLanden`.
* `quadraticTransformationP_inverse`, `quadraticTransformationP_inverse_sub_real`: the inverse
  relations (DLMF 19.22.23).

## Implementation notes

* (19.22.22) comes from
  `Carlson.TwoVariable.carlsonRC_sq_eq`, and (19.22.18) for real positive `x, y, z` with
  `(z - x)(z - y) ≥ 0` (Landen/Gauss, `Carlson.carlsonRF_landen_explicit`) and for
  `x < z < y` (conjugate `z±`, `Carlson.carlsonRF_landen_conj`), all in `lean-codes`.
* Iterating Bartky's transformation and bounding the remainder by a geometric sequence proves the
  complete third-kind AGM formula for positive fourth argument. The negative fourth argument is
  reduced to its positive companion by DLMF 19.21.12.
* **Branches.** `p±`, `z±` are defined with principal square roots as printed in (19.22.5),
  (19.22.16). The identities `p₊p₋ = pa`, `p₊² + p₋² = p² + xy` (19.22.6) hold for all complex
  values; the last two identities of (19.22.6), (19.22.17) involve `√((p²-x²)(p²-y²))` and are
  stated for real `p ≥ x, y > 0` (for complex arguments the printed square roots need a branch
  convention). The second equation of (19.22.23) is stated likewise for real positive data with
  `z ≥ x, y`.
* The prose 19.22.iii.p2–p4 (ascending Landen versus descending Gauss; conjugate `z±` when `z`
  lies between `x` and `y`; caution on (19.22.23)) is commentary on the stated formulas.

## References

* NIST DLMF §19.22.
-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology NNReal

namespace DLMF.EllipticIntegrals

/-- DLMF 19.22.11 (last sentence): `Qₙ` has the sign of `a₀ - g₀` for `n ≥ 1`. -/
@[dlmf 19.22.E11]
theorem agmQ_sign {a₀ g₀ : ℝ≥0} (ha : 0 < a₀) (hg : 0 < g₀) (n : ℕ) :
    SignType.sign (agmQ a₀ g₀ (n + 1)) = SignType.sign ((a₀ : ℝ) - g₀) := by
  have ha' : (0 : ℝ) < a₀ := ha
  have hg' : (0 : ℝ) < g₀ := hg
  have hpos : ∀ n, 0 < agmA a₀ g₀ n + agmG a₀ g₀ n := by
    intro n
    cases n with
    | zero => simp only [agmA, agmG]; linarith
    | succ n =>
      simp only [agmA, agmG]
      have h0 : (0 : ℝ≥0) < (NNReal.agmSequences a₀ g₀ 0).1 := by
        rw [NNReal.agmSequences_zero]; exact NNReal.sqrt_pos.mpr (mul_pos ha hg)
      have h1 : (0 : ℝ≥0) < (NNReal.agmSequences a₀ g₀ n).1 :=
        lt_of_lt_of_le h0 (NNReal.agmSequences_fst_monotone (Nat.zero_le n))
      have h2 := NNReal.agmSequences_fst_le_snd (x := a₀) (y := g₀) n n
      have h1' : (0 : ℝ) < ((NNReal.agmSequences a₀ g₀ n).1 : ℝ) := by exact_mod_cast h1
      have h2' : ((NNReal.agmSequences a₀ g₀ n).1 : ℝ) ≤
          ((NNReal.agmSequences a₀ g₀ n).2 : ℝ) := by exact_mod_cast h2
      linarith
  have hrec : ∀ m, agmQ a₀ g₀ (m + 2) = agmQ a₀ g₀ (m + 1) *
      ((agmA a₀ g₀ (m + 1) - agmG a₀ g₀ (m + 1)) *
        (1 / (2 * (agmA a₀ g₀ (m + 1) + agmG a₀ g₀ (m + 1))))) := by
    intro m
    rw [agmQ]
    have := (hpos (m + 1)).ne'
    field_simp
  have hQ1 : agmQ a₀ g₀ 1 = ((a₀ : ℝ) - g₀) * (1 / (2 * ((a₀ : ℝ) + g₀))) := by
    simp only [agmQ, agmA, agmG]
    have : (a₀ : ℝ) + g₀ ≠ 0 := by linarith
    field_simp
  have hc : ∀ m, 0 < 1 / (2 * (agmA a₀ g₀ m + agmG a₀ g₀ m)) := fun m => by
    have := hpos m; positivity
  by_cases he : a₀ = g₀
  · subst he
    have h0 : ∀ m, agmQ a₀ a₀ (m + 1) = 0 := by
      intro m
      induction m with
      | zero => rw [hQ1]; simp
      | succ m ih => rw [hrec, ih, zero_mul]
    rw [h0]; simp
  · have hd : ∀ m, 0 < agmA a₀ g₀ (m + 1) - agmG a₀ g₀ (m + 1) := by
      intro m
      simp only [agmA, agmG]
      have h := NNReal.agmSequences_fst_lt_snd_of_ne he m m
      have h' : ((NNReal.agmSequences a₀ g₀ m).1 : ℝ) <
          ((NNReal.agmSequences a₀ g₀ m).2 : ℝ) := by exact_mod_cast h
      linarith
    induction n with
    | zero =>
      have hc0 : (0 : ℝ) < 1 / (2 * ((a₀ : ℝ) + g₀)) := by positivity
      rw [hQ1, sign_mul, sign_pos hc0, mul_one]
    | succ m ih =>
      rw [hrec, sign_mul, ih, sign_pos (mul_pos (hd m) (hc (m + 1))), mul_one]

/-- DLMF 19.22.13: `pₙ₊₁ = (pₙ² + aₙgₙ)/(2pₙ)`, `εₙ = (pₙ² - aₙgₙ)/(pₙ² + aₙgₙ)`, `Q₀ = 1`,
`Qₙ₊₁ = (1/2) Qₙ εₙ`. -/
@[expose]
def agmP (a₀ g₀ : ℝ≥0) (p₀ : ℝ) : ℕ → ℝ
  | 0 => p₀
  | n + 1 => (agmP a₀ g₀ p₀ n ^ 2 + agmA a₀ g₀ n * agmG a₀ g₀ n) / (2 * agmP a₀ g₀ p₀ n)

/-- DLMF 19.22.13: the sequence `Qₙ` for `R_J`. -/
@[expose]
def agmQJ (a₀ g₀ : ℝ≥0) (p₀ : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 / 2) * agmQJ a₀ g₀ p₀ n *
      ((agmP a₀ g₀ p₀ n ^ 2 - agmA a₀ g₀ n * agmG a₀ g₀ n) /
        (agmP a₀ g₀ p₀ n ^ 2 + agmA a₀ g₀ n * agmG a₀ g₀ n))

/-- DLMF 19.22.12 with 19.22.13: `R_J(0, g₀², a₀², p₀²) = 3π/(4 M p₀²) ∑ Qₙ`, `p₀ > 0`. -/
@[dlmf 19.22.E12, dlmf 19.22.E13]
theorem symmetricEllipticRJ_zero_agm {a₀ g₀ : ℝ≥0} (ha : 0 < a₀) (hg : 0 < g₀) {p₀ : ℝ}
    (hp : 0 < p₀) :
    HasSum (fun n => ((3 * π / (4 * (NNReal.agm a₀ g₀ : ℝ) * p₀ ^ 2) * agmQJ a₀ g₀ p₀ n : ℝ) : ℂ))
      (symmetricEllipticRJ 0 (((g₀ : ℝ) : ℂ) ^ 2) (((a₀ : ℝ) : ℂ) ^ 2) ((p₀ : ℂ) ^ 2)) := by
  let A := agmA a₀ g₀
  let G := agmG a₀ g₀
  let P := agmP a₀ g₀ p₀
  let Q := agmQJ a₀ g₀ p₀
  let E (n : ℕ) := (P n ^ 2 - A n * G n) / (P n ^ 2 + A n * G n)
  let R (n : ℕ) := symmetricEllipticRJ 0 ((A n : ℂ) ^ 2) ((G n : ℂ) ^ 2) ((P n : ℂ) ^ 2)
  let H (n : ℕ) := 2 * (P n : ℂ) ^ 2 * R n
  let K (n : ℕ) := symmetricEllipticRF 0 ((A n : ℂ) ^ 2) ((G n : ℂ) ^ 2)
  let C := 3 * K 0
  have hAG (n : ℕ) : 0 < A n ∧ 0 < G n := by
    induction n with
    | zero => exact ⟨by simpa only [A, agmA, NNReal.coe_pos] using ha, by
        simpa only [G, agmG, NNReal.coe_pos] using hg⟩
    | succ n ih =>
      obtain ⟨hA, hG⟩ := ih
      dsimp only [A, G] at *
      rw [agmA_succ, agmG_succ]
      constructor <;> positivity
  have hP (n : ℕ) : 0 < P n := by
    induction n with
    | zero => exact hp
    | succ n ih =>
      obtain ⟨hA, hG⟩ := hAG n
      dsimp only [P, A, G, agmP] at *
      positivity
  have hAc (n : ℕ) : (A (n + 1) : ℂ) = ((A n : ℂ) + (G n : ℂ)) / 2 := by
    exact_mod_cast agmA_succ a₀ g₀ n
  have hGc (n : ℕ) : (G (n + 1) : ℂ) ^ 2 = (A n : ℂ) * (G n : ℂ) := by
    have h : G (n + 1) ^ 2 = A n * G n := by
      have := mul_pos (hAG n).1 (hAG n).2
      simp only [A, G, agmG_succ, Real.sq_sqrt this.le]
    exact_mod_cast h
  have hPc (n : ℕ) : (P (n + 1) : ℂ) =
      ((P n : ℂ) ^ 2 + (A n : ℂ) * (G n : ℂ)) / (2 * (P n : ℂ)) := by
    have h : P (n + 1) = (P n ^ 2 + A n * G n) / (2 * P n) := rfl
    exact_mod_cast h
  have hQ (n : ℕ) : Q (n + 1) = Q n * (E n / 2) := by
    dsimp only [Q, E, A, G, P, agmQJ]
    ring
  have hK (n : ℕ) : K n = K 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := symmetricEllipticRF_zero_sq (x := A n) (y := G n)
        (by simpa only [ofReal_re] using (hAG n).1)
        (by simpa only [ofReal_re] using (hAG n).2)
      rw [← hGc n, ← hAc n, symmetricEllipticRF_comm_right 0 ((A (n + 1) : ℂ) ^ 2)] at h
      exact h.symm.trans ih
  have hrec (n : ℕ) : H n = C + (↑(E n / 2) : ℂ) * H (n + 1) := by
    have h := symmetricEllipticRJ_zero_sq_bartky (x := A n) (y := G n) (p := P n)
      (by simpa only [ofReal_re] using (hAG n).1)
      (by simpa only [ofReal_re] using (hAG n).2)
      (by simpa only [ofReal_re] using hP n) (ofReal_im _) (ofReal_im _) (ofReal_im _)
    rw [← hPc n, ← hGc n, ← hAc n,
      symmetricEllipticRJ_comm_right 0 ((A (n + 1) : ℂ) ^ 2),
      symmetricEllipticRF_comm_right 0 ((A (n + 1) : ℂ) ^ 2)] at h
    have h' : H n = (P (n + 1) : ℂ) * (((P n : ℂ) ^ 2 - (G (n + 1) : ℂ) ^ 2) /
        (2 * (P n : ℂ))) * R (n + 1) + 3 * K (n + 1) := h
    rw [h', hK]
    have hcoef : (P (n + 1) : ℂ) * (((P n : ℂ) ^ 2 - (G (n + 1) : ℂ) ^ 2) /
        (2 * (P n : ℂ))) = (↑(E n / 2) : ℂ) * (2 * (P (n + 1) : ℂ) ^ 2) := by
      have hd := add_pos (sq_pos_of_pos (hP n)) (mul_pos (hAG n).1 (hAG n).2)
      have hd' : (P n : ℂ) ^ 2 + (A n : ℂ) * (G n : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      have hp' : (P n : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hP n).ne'
      rw [hGc n, hPc n]
      dsimp only [E]
      push_cast
      field_simp [hd', hp']
    rw [hcoef, mul_assoc, add_comm]
  have hE (n : ℕ) : |E n| ≤ 1 := by
    have h1 := sq_nonneg (P n)
    have h2 := mul_pos (hAG n).1 (hAG n).2
    have h3 : 0 < P n ^ 2 + A n * G n := by positivity
    dsimp only [E]
    rw [abs_div, abs_of_pos h3, div_le_one h3]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hQbound (n : ℕ) : |Q n| ≤ (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp [Q, agmQJ]
    | succ n ih =>
      rw [hQ, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), pow_succ]
      exact mul_le_mul ih ((div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).2 (hE n))
        (by positivity) (by positivity)
  have hHbound (n : ℕ) : ‖H n‖ ≤ 6 * (K 0).re := by
    have h := norm_sq_mul_symmetricEllipticRJ_zero_le (sq_pos_of_pos (hAG n).1)
      (sq_pos_of_pos (hAG n).2) (hP n)
    simp only [ofReal_pow] at h
    exact h.trans_eq (congrArg (fun w : ℂ => 6 * w.re) (hK n))
  have hsmall : Tendsto (fun n : ℕ => (Q n : ℂ) * H n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => (1 / 2 : ℝ) ^ n * (6 * (K 0).re)) ?_ ?_
    · intro n
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hQbound n) (hHbound n) (norm_nonneg _) (by positivity)
    · simpa only [zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).mul_const (6 * (K 0).re))
  have hfin (n : ℕ) : H 0 = (∑ i ∈ Finset.range n, C * (Q i : ℂ)) + (Q n : ℂ) * H n := by
    induction n with
    | zero => simp [Q, agmQJ]
    | succ n ih =>
      rw [Finset.sum_range_succ, hQ n, ofReal_mul]
      linear_combination ih + (Q n : ℂ) * hrec n
  have hsumNorm : Summable (fun n : ℕ => ‖C * (Q n : ℂ)‖) := by
    simp only [norm_mul]
    exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      simpa only [norm_real, Real.norm_eq_abs] using hQbound n) summable_geometric_two).mul_left _
  have hsum : HasSum (fun n : ℕ => C * (Q n : ℂ)) (H 0) := by
    refine (hasSum_iff_tendsto_nat_of_summable_norm hsumNorm).2 ?_
    have h := (tendsto_const_nhds (x := H 0)).sub hsmall
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    linear_combination hfin n
  let M := (NNReal.agm a₀ g₀ : ℝ)
  have hMpos : 0 < M := by
    dsimp only [M]
    exact_mod_cast NNReal.agm_pos ha hg
  have hM : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hMpos.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hK0 : K 0 = (π : ℂ) / (2 * (M : ℂ)) := by
    have h := symmetricEllipticRF_zero_eq_inv_agm ha hg
    have h' : 2 / (π : ℂ) * K 0 = (M : ℂ)⁻¹ := h
    field_simp [hπ, hM] at h' ⊢
    exact h'
  have hp0 : (p₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  convert hsum.mul_left (2 * (p₀ : ℂ) ^ 2)⁻¹ using 1
  · funext n
    dsimp only [C, Q]
    rw [hK0]
    push_cast
    have hm : (((NNReal.agm a₀ g₀ : ℝ)) : ℂ) = (M : ℂ) := rfl
    rw [hm]
    field_simp [hM, hp0]
    ring
  · dsimp only [H, R, P, A, G, agmA, agmG, agmP]
    rw [symmetricEllipticRJ_comm_right, ← mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero _ hp0)), one_mul]

/-- Helper for 19.22.13: the Heron-type iteration `pₙ₊₁ = (pₙ² + aₙgₙ)/(2pₙ)` along a genuine
AGM pair `(aₙ, gₙ)` converges to the common limit, via
`pₙ₊₁² - aₙ₊₁² = (pₙ² - aₙ²)(pₙ² - gₙ²)/(4pₙ²)`. -/
private lemma tendsto_heron_of_agm {a g p : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ n, 0 < g n)
    (hga : ∀ n, g n ≤ a n)
    (ha : ∀ n, a (n + 1) = (a n + g n) / 2) (hgs : ∀ n, g (n + 1) ^ 2 = a n * g n)
    (hp0 : 0 < p 0) (hp : ∀ n, p (n + 1) = (p n ^ 2 + a n * g n) / (2 * p n))
    (haM : Tendsto a atTop (𝓝 M)) : Tendsto p atTop (𝓝 M) := by
  have hpos : ∀ n, 0 < p n := by
    intro n
    induction n with
    | zero => exact hp0
    | succ n ih =>
      rw [hp]
      have hn := hg n
      have han : 0 < a n := hn.trans_le (hga n)
      positivity
  have he : ∀ n, p (n + 1) ^ 2 - a (n + 1) ^ 2 =
      (p n ^ 2 - a n ^ 2) * ((p n ^ 2 - g n ^ 2) / (4 * p n ^ 2)) := by
    intro n
    rw [hp, ha]
    have := (hpos n).ne'
    field_simp
    ring
  have hpg : ∀ n, g (n + 1) ^ 2 ≤ p (n + 1) ^ 2 := by
    intro n
    have h : p (n + 1) ^ 2 - g (n + 1) ^ 2 = (p n ^ 2 - a n * g n) ^ 2 / (4 * p n ^ 2) := by
      rw [hp, hgs]
      have := (hpos n).ne'
      field_simp
      ring
    have : 0 ≤ (p n ^ 2 - a n * g n) ^ 2 / (4 * p n ^ 2) := by positivity
    linarith
  have hr : ∀ n, |p (n + 2) ^ 2 - a (n + 2) ^ 2| ≤ |p (n + 1) ^ 2 - a (n + 1) ^ 2| / 4 := by
    intro n
    rw [he (n + 1), abs_mul]
    have hp2 : 0 < p (n + 1) ^ 2 := by have := hpos (n + 1); positivity
    have h0 : 0 ≤ (p (n + 1) ^ 2 - g (n + 1) ^ 2) / (4 * p (n + 1) ^ 2) :=
      div_nonneg (by linarith [hpg n]) (by positivity)
    have h1 : (p (n + 1) ^ 2 - g (n + 1) ^ 2) / (4 * p (n + 1) ^ 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (g (n + 1))]
    rw [abs_of_nonneg h0]
    have := abs_nonneg (p (n + 1) ^ 2 - a (n + 1) ^ 2)
    nlinarith
  have hgeom : ∀ n, |p (n + 1) ^ 2 - a (n + 1) ^ 2| ≤
      |p 1 ^ 2 - a 1 ^ 2| * (1 / 4 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc |p (n + 1 + 1) ^ 2 - a (n + 1 + 1) ^ 2| ≤ |p (n + 1) ^ 2 - a (n + 1) ^ 2| / 4 := hr n
        _ ≤ (|p 1 ^ 2 - a 1 ^ 2| * (1 / 4 : ℝ) ^ n) / 4 := by gcongr
        _ = _ := by ring
  have he0 : Tendsto (fun n => p (n + 1) ^ 2 - a (n + 1) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => |p 1 ^ 2 - a 1 ^ 2| * (1 / 4 : ℝ) ^ n)
      (fun n => ?_) ?_
    · exact (Real.norm_eq_abs _).le.trans (hgeom n)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).const_mul |p 1 ^ 2 - a 1 ^ 2|
  have ha1 : Tendsto (fun n => a (n + 1)) atTop (𝓝 M) :=
    haM.comp (tendsto_add_atTop_nat 1)
  have hsq : Tendsto (fun n => p (n + 1) ^ 2) atTop (𝓝 (M ^ 2)) := by
    have := he0.add (ha1.pow 2)
    simpa using this
  have hsqrt := (Real.continuous_sqrt.tendsto _).comp hsq
  rw [Real.sqrt_sq hM] at hsqrt
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hsqrt.congr fun n => ?_
  simp only [Function.comp_apply]
  exact Real.sqrt_sq (hpos (n + 1)).le

/-- DLMF 19.22.13 (convergence statement): `pₙ → M(a₀, g₀)` and `εₙ → 0` (quadratically). -/
@[dlmf 19.22.E13]
theorem tendsto_agmP {a₀ g₀ : ℝ≥0} (ha : 0 < a₀) (hg : 0 < g₀) {p₀ : ℝ} (hp : 0 < p₀) :
    Tendsto (agmP a₀ g₀ p₀) atTop (𝓝 (NNReal.agm a₀ g₀ : ℝ)) := by
  have hA : ∀ n, agmA a₀ g₀ (n + 2) = (agmA a₀ g₀ (n + 1) + agmG a₀ g₀ (n + 1)) / 2 := by
    intro n
    simp only [agmA, agmG]
    rw [NNReal.agmSequences_succ' (n := n)]
    push_cast; ring
  have hG : ∀ n, agmG a₀ g₀ (n + 2) ^ 2 = agmA a₀ g₀ (n + 1) * agmG a₀ g₀ (n + 1) := by
    intro n
    simp only [agmA, agmG]
    rw [NNReal.agmSequences_succ' (n := n)]
    rw [← NNReal.coe_pow, NNReal.sq_sqrt]
    push_cast
    ring
  have hG0 : ∀ n, 0 < agmG a₀ g₀ (n + 1) := by
    intro n
    simp only [agmG]
    have h0 : (0 : ℝ≥0) < (NNReal.agmSequences a₀ g₀ 0).1 := by
      rw [NNReal.agmSequences_zero]; exact NNReal.sqrt_pos.mpr (mul_pos ha hg)
    have h1 : (0 : ℝ≥0) < (NNReal.agmSequences a₀ g₀ n).1 :=
      lt_of_lt_of_le h0 (NNReal.agmSequences_fst_monotone (Nat.zero_le n))
    exact_mod_cast h1
  have hGA : ∀ n, agmG a₀ g₀ (n + 1) ≤ agmA a₀ g₀ (n + 1) := by
    intro n
    simp only [agmA, agmG]
    exact_mod_cast NNReal.agmSequences_fst_le_snd n n
  have hP1 : 0 < agmP a₀ g₀ p₀ 1 := by
    simp only [agmP, agmA, agmG]
    have : (0 : ℝ) < a₀ := ha
    have : (0 : ℝ) < g₀ := hg
    positivity
  have hlim : Tendsto (fun n => agmA a₀ g₀ (n + 1)) atTop (𝓝 (NNReal.agm a₀ g₀ : ℝ)) := by
    have := NNReal.tendsto_coe.mpr (NNReal.tendsto_agmSequences_snd_agm (x := a₀) (y := g₀))
    refine this.congr fun n => ?_
    simp [agmA]
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_heron_of_agm (a := fun n => agmA a₀ g₀ (n + 1)) (g := fun n => agmG a₀ g₀ (n + 1))
    (NNReal.coe_nonneg _) hG0 hGA hA hG hP1 (fun n => rfl) hlim

/-- DLMF 19.22.14 with 19.22.15: the Cauchy principal value
`R_J(0, g₀², a₀², -q₀²) = -3π/(4M(q₀² + a₀²)) (2 + (a₀² - g₀²)/(q₀² + g₀²) ∑ Qₙ)`, with (19.22.13)
started from `p₀² = a₀²(q₀² + g₀²)/(q₀² + a₀²)`, `q₀ > 0`. -/
@[dlmf 19.22.E14, dlmf 19.22.E15]
theorem symmetricEllipticRJ_zero_agm_neg {a₀ g₀ : ℝ≥0} (ha : 0 < a₀) (hg : 0 < g₀) {q₀ : ℝ}
    (hq : 0 < q₀) :
    let p₀ : ℝ := Real.sqrt ((a₀ : ℝ) ^ 2 * (q₀ ^ 2 + (g₀ : ℝ) ^ 2) / (q₀ ^ 2 + (a₀ : ℝ) ^ 2))
    symmetricEllipticRJ 0 (((g₀ : ℝ) : ℂ) ^ 2) (((a₀ : ℝ) : ℂ) ^ 2) ((-q₀ ^ 2 : ℝ) : ℂ) =
      ((-3 * π / (4 * (NNReal.agm a₀ g₀ : ℝ) * (q₀ ^ 2 + (a₀ : ℝ) ^ 2)) *
        (2 + ((a₀ : ℝ) ^ 2 - (g₀ : ℝ) ^ 2) / (q₀ ^ 2 + (g₀ : ℝ) ^ 2) *
          ∑' n, agmQJ a₀ g₀ p₀ n) : ℝ) : ℂ) := by
  intro p₀
  let A : ℝ := a₀
  let G : ℝ := g₀
  let M : ℝ := NNReal.agm a₀ g₀
  let D := q₀ ^ 2 + A ^ 2
  let E := q₀ ^ 2 + G ^ 2
  let S := ∑' n, agmQJ a₀ g₀ p₀ n
  let C : ℝ := 3 * π / (4 * M)
  have hA : 0 < A := by exact_mod_cast ha
  have hG : 0 < G := by exact_mod_cast hg
  have hD : 0 < D := by dsimp only [D]; positivity
  have hE : 0 < E := by dsimp only [E]; positivity
  have hr : 0 < A ^ 2 * E / D := by positivity
  have hp₀ : 0 < p₀ := Real.sqrt_pos.mpr hr
  have hpsq : p₀ ^ 2 = A ^ 2 * E / D := Real.sq_sqrt hr.le
  have hD' : (D : ℂ) ≠ 0 := ofReal_ne_zero.mpr hD.ne'
  have hc : SymmetricThirdKindEndpoint.negativeParameterCompanion (A ^ 2) (-q₀ ^ 2) (G ^ 2) =
      p₀ ^ 2 := by
    rw [hpsq]
    dsimp only [SymmetricThirdKindEndpoint.negativeParameterCompanion, D, E]
    rw [show -q₀ ^ 2 - G ^ 2 = -(q₀ ^ 2 + G ^ 2) by ring,
      show -q₀ ^ 2 - A ^ 2 = -(q₀ ^ 2 + A ^ 2) by ring, mul_neg, neg_div_neg_eq]
  have hcomp := SymmetricThirdKindEndpoint.negativeParameterCompanion_change
    (z := A ^ 2) (y := G ^ 2) (p := -q₀ ^ 2)
    (sq_pos_of_pos hA) (neg_neg_of_pos (sq_pos_of_pos hq)) (sq_pos_of_pos hG)
  rw [hc] at hcomp
  have hchange : -(D : ℂ) * symmetricEllipticRJ 0 ((G : ℂ) ^ 2) ((A : ℂ) ^ 2) (↑(-q₀ ^ 2 : ℝ)) +
      ((p₀ : ℂ) ^ 2 - (A : ℂ) ^ 2) * symmetricEllipticRJ 0 ((G : ℂ) ^ 2) ((A : ℂ) ^ 2)
        ((p₀ : ℂ) ^ 2) = 3 * symmetricEllipticRF 0 ((G : ℂ) ^ 2) ((A : ℂ) ^ 2) := by
    rw [show -q₀ ^ 2 - A ^ 2 = -D by dsimp only [D]; ring] at hcomp
    simpa only [ofReal_sub, ofReal_neg, ofReal_pow] using hcomp
  have hM : (M : ℂ) ≠ 0 := by
    have hMpos : 0 < M := by dsimp only [M]; exact_mod_cast (NNReal.agm_pos ha hg)
    exact ofReal_ne_zero.mpr hMpos.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hRF : 3 * symmetricEllipticRF 0 ((G : ℂ) ^ 2) ((A : ℂ) ^ 2) = (2 : ℂ) * (C : ℂ) := by
    have H : 2 / (π : ℂ) * symmetricEllipticRF 0 ((A : ℂ) ^ 2) ((G : ℂ) ^ 2) = (M : ℂ)⁻¹ :=
      symmetricEllipticRF_zero_eq_inv_agm ha hg
    rw [symmetricEllipticRF_comm_right 0 ((G : ℂ) ^ 2)] at H
    simp only [C, ofReal_div, ofReal_mul, ofReal_ofNat]
    field_simp [hM, hπ] at H ⊢
    linear_combination 2 * H
  have hRJ : symmetricEllipticRJ 0 ((G : ℂ) ^ 2) ((A : ℂ) ^ 2) ((p₀ : ℂ) ^ 2) =
      (C : ℂ) / (p₀ : ℂ) ^ 2 * (S : ℂ) := by
    have H := (symmetricEllipticRJ_zero_agm ha hg hp₀).tsum_eq
    simp only [← Complex.ofReal_tsum, tsum_mul_left] at H
    rw [← H]
    simp only [S, C, M, ofReal_mul, ofReal_div, ofReal_pow, ofReal_ofNat]
    ring
  have hratio : (p₀ ^ 2 - A ^ 2) / p₀ ^ 2 = -((A ^ 2 - G ^ 2) / E) := by
    rw [hpsq]
    field_simp [hD.ne', hE.ne', hA.ne']
    dsimp only [D, E]
    ring
  have hratio' : ((p₀ : ℂ) ^ 2 - (A : ℂ) ^ 2) / (p₀ : ℂ) ^ 2 =
      -↑((A ^ 2 - G ^ 2) / E) := by exact_mod_cast hratio
  rw [hRF, hRJ] at hchange
  have hpterm : ((p₀ : ℂ) ^ 2 - (A : ℂ) ^ 2) * ((C : ℂ) / (p₀ : ℂ) ^ 2 * (S : ℂ)) =
      -(C : ℂ) * ↑((A ^ 2 - G ^ 2) / E) * (S : ℂ) := by
    calc
      _ = (C : ℂ) * (((p₀ : ℂ) ^ 2 - (A : ℂ) ^ 2) / (p₀ : ℂ) ^ 2) * (S : ℂ) := by ring
      _ = _ := by rw [hratio']; ring
  rw [hpterm] at hchange
  have hgoal :
      symmetricEllipticRJ 0 ((G : ℂ) ^ 2) ((A : ℂ) ^ 2) (↑(-q₀ ^ 2 : ℝ)) =
        -(C : ℂ) / (D : ℂ) * (2 + ↑((A ^ 2 - G ^ 2) / E) * (S : ℂ)) := by
    apply mul_left_cancel₀ hD'
    field_simp [hD']
    linear_combination -hchange
  convert hgoal using 1
  change ((-3 * π / (4 * M * D) * (2 + (A ^ 2 - G ^ 2) / E * S) : ℝ) : ℂ) = _
  have he : -3 * π / (4 * M * D) = -C / D := by
    dsimp only [C]
    rw [neg_div, div_div]
    ring
  rw [he]
  simp only [ofReal_mul, ofReal_div, ofReal_neg, ofReal_add, ofReal_ofNat]

/-! ### §19.22(iii) Incomplete integrals -/

/-- DLMF 19.22.18, real case `x, y, z > 0`, `(z - x)(z - y) ≥ 0` (ascending Landen for
`x, y < z`, descending Gauss for `z < x, y`). From `Carlson.carlsonRF_landen_explicit`. -/
@[dlmf 19.22.E18]
theorem symmetricEllipticRF_sq_landen_real {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hzxy : 0 ≤ (z - x) * (z - y)) :
    symmetricEllipticRF ((x ^ 2 : ℝ) : ℂ) ((y ^ 2 : ℝ) : ℂ) ((z ^ 2 : ℝ) : ℂ) =
      symmetricEllipticRF ((((x + y) / 2) ^ 2 : ℝ) : ℂ)
        ((((Real.sqrt ((z + x) * (z + y)) - Real.sqrt ((z - x) * (z - y))) / 2) ^ 2 : ℝ) : ℂ)
        ((((Real.sqrt ((z + x) * (z + y)) + Real.sqrt ((z - x) * (z - y))) / 2) ^ 2 : ℝ) : ℂ) := by
  have hpos : ∀ {w : ℝ}, 0 < w → ((w ^ 2 : ℝ) : ℂ) ∈ slitPlane := fun hw =>
    ofReal_mem_slitPlane.mpr (by positivity)
  set P := Real.sqrt ((z + x) * (z + y))
  set Q := Real.sqrt ((z - x) * (z - y))
  have hP2 : P ^ 2 = (z + x) * (z + y) := Real.sq_sqrt (by positivity)
  have hQ2 : Q ^ 2 = (z - x) * (z - y) := Real.sq_sqrt hzxy
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hPQ : Q < P := Real.sqrt_lt_sqrt hzxy (by nlinarith)
  have h := Carlson.carlsonRF_landen_explicit hx hy hz hzxy
  rw [symmetricEllipticRF_eq_carlsonRF (hpos hx) (hpos hy) (hpos hz), h,
    symmetricEllipticRF_comm_right,
        symmetricEllipticRF_eq_carlsonRF (hpos (by positivity)) (hpos (by linarith))
      (hpos (by linarith))]

/-- DLMF 19.22.18, real case `x < z < y` (then `z±` are complex conjugates). From
`Carlson.carlsonRF_landen_conj`. -/
@[dlmf 19.22.E18]
theorem symmetricEllipticRF_sq_landen_conj {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxz : x < z) (hzy : z < y) :
    symmetricEllipticRF ((x ^ 2 : ℝ) : ℂ) ((y ^ 2 : ℝ) : ℂ) ((z ^ 2 : ℝ) : ℂ) =
      symmetricEllipticRF ((((x + y) / 2) ^ 2 : ℝ) : ℂ)
        ((((Real.sqrt ((z + x) * (z + y)) : ℂ) + I * Real.sqrt ((z - x) * (y - z))) / 2) ^ 2)
        ((((Real.sqrt ((z + x) * (z + y)) : ℂ) - I * Real.sqrt ((z - x) * (y - z))) / 2) ^ 2) := by
  have h := Carlson.carlsonRF_landen_conj hx hy hz hxz hzy
  have hpos : ∀ {w : ℝ}, 0 < w → ((w ^ 2 : ℝ) : ℂ) ∈ slitPlane := fun hw =>
    ofReal_mem_slitPlane.mpr (by positivity)
  have ha : 0 < Real.sqrt ((z + x) * (z + y)) := Real.sqrt_pos.mpr (by positivity)
  have h1 : (((Real.sqrt ((z + x) * (z + y)) : ℂ) + I * Real.sqrt ((z - x) * (y - z))) / 2) ^ 2
      ∈ slitPlane := Complex.sq_mem_slitPlane_of_re_pos (by simp; positivity)
  have h2 : (((Real.sqrt ((z + x) * (z + y)) : ℂ) - I * Real.sqrt ((z - x) * (y - z))) / 2) ^ 2
      ∈ slitPlane := Complex.sq_mem_slitPlane_of_re_pos (by simp; positivity)
  rw [symmetricEllipticRF_eq_carlsonRF (hpos hx) (hpos hy) (hpos hz), h,
    symmetricEllipticRF_eq_carlsonRF (hpos (by positivity)) h1 h2]

/-- DLMF 19.22.17 (first two identities, all complex values): `z₊ z₋ = za`,
`z₊² + z₋² = z² + xy`. (The other two are those of `quadraticTransformationP_sub_real` with
`p := z`.) -/
@[dlmf 19.22.E17]
theorem quadraticTransformationP_mul_add_z (x y z : ℂ) :
    quadraticTransformationP 1 x y z * quadraticTransformationP (-1) x y z = z * ((x + y) / 2) ∧
      quadraticTransformationP 1 x y z ^ 2 + quadraticTransformationP (-1) x y z ^ 2 =
          z ^ 2 + x * y :=
  quadraticTransformationP_mul_add x y z

/-- DLMF 19.22.22: `R_C(x², y²) = R_C(a², ay)`, `a = (x + y)/2`, `Re x, Re y > 0`. From
`Carlson.TwoVariable.carlsonRC_sq_eq`. -/
@[dlmf 19.22.E22]
theorem symmetricEllipticRC_sq {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    symmetricEllipticRC (x ^ 2) (y ^ 2) =
        symmetricEllipticRC (((x + y) / 2) ^ 2) ((x + y) / 2 * y) := by
  have ha := re_half_add_pos hx hy
  rw [symmetricEllipticRC_eq_carlsonRC (Complex.sq_mem_slitPlane_of_re_pos hx)
      (Complex.sq_mem_slitPlane_of_re_pos hy),
    symmetricEllipticRC_eq_carlsonRC (Complex.sq_mem_slitPlane_of_re_pos ha)
        (Carlson.mul_mem_slitPlane_of_re_pos ha hy),
    Carlson.TwoVariable.carlsonRC_sq_eq x y hx hy]

/-- DLMF 19.22.23 (first and third equations, all complex values with `a ≠ 0`):
`x + y = 2a` and `z = z₊ z₋ / a`, `a = (x + y)/2`. -/
@[dlmf 19.22.E23]
theorem quadraticTransformationP_inverse (x y z : ℂ) (ha : (x + y) / 2 ≠ 0) :
    x + y = 2 * ((x + y) / 2) ∧
      z = quadraticTransformationP 1 x y z * quadraticTransformationP (-1) x y z /
          ((x + y) / 2) := by
  refine ⟨by ring, ?_⟩
  have h2 : x + y ≠ 0 := by intro h; apply ha; simp [h]
  rw [(quadraticTransformationP_mul_add x y z).1]; field_simp

/-- DLMF 19.22.23 (second equation), real case `x ≥ y > 0`, `z ≥ x`:
`x - y = (2/a) √((a² - z₊²)(a² - z₋²))`. -/
@[dlmf 19.22.E23]
theorem quadraticTransformationP_inverse_sub_real {x y z : ℝ} (hy : 0 < y) (hxy : y ≤ x)
    (hzx : x ≤ z) :
    let zp : ℝ := (Real.sqrt ((z + x) * (z + y)) + Real.sqrt ((z - x) * (z - y))) / 2
    let zm : ℝ := (Real.sqrt ((z + x) * (z + y)) - Real.sqrt ((z - x) * (z - y))) / 2
    x - y = 2 / ((x + y) / 2) *
        Real.sqrt ((((x + y) / 2) ^ 2 - zp ^ 2) * (((x + y) / 2) ^ 2 - zm ^ 2)) := by
  dsimp only
  let A := Real.sqrt ((z + x) * (z + y))
  let B := Real.sqrt ((z - x) * (z - y))
  let a := (x + y) / 2
  have hA : A ^ 2 = (z + x) * (z + y) := Real.sq_sqrt (by
    have hx : 0 < x := hy.trans_le hxy
    have hz : 0 < z := hx.trans_le hzx
    positivity)
  have hB : B ^ 2 = (z - x) * (z - y) := Real.sq_sqrt (mul_nonneg
    (sub_nonneg.mpr hzx) (sub_nonneg.mpr (hxy.trans hzx)))
  have ha : 0 < a := by dsimp [a]; linarith
  have hprod : (a ^ 2 - ((A + B) / 2) ^ 2) * (a ^ 2 - ((A - B) / 2) ^ 2) =
      (a * (x - y) / 2) ^ 2 := by
    calc _ = a ^ 4 - a ^ 2 * (A ^ 2 + B ^ 2) / 2 + (A ^ 2 - B ^ 2) ^ 2 / 16 := by ring
      _ = _ := by rw [hA, hB]; dsimp [a]; ring
  change x - y = 2 / a * Real.sqrt ((a ^ 2 - ((A + B) / 2) ^ 2) * (a ^ 2 - ((A - B) / 2) ^ 2))
  rw [hprod, Real.sqrt_sq (by positivity)]
  field_simp

end DLMF.EllipticIntegrals
