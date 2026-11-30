/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.Basic.AskeyScheme
public import DLMF.Gamma.Integrals.WilsonContour
import DLMF.Gamma.Integrals.FourierAndTrigamma
import DLMF.Gamma.SpecialValues
import DLMF.Gamma.Pochhammer
import DLMF.Hypergeometric.Basic.CutPlane
import DLMF.Hypergeometric.EulerIntegral
import DLMF.Hypergeometric.Saalschutz
import DLMF.Hypergeometric.Basic.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Wilson polynomial moments and orthogonality

The de Branges–Wilson integral in DLMF 5.13.5 and its three-parameter
limit evaluate the moments obtained by shifting two of the Gamma parameters.
The Pfaff–Saalschütz and Chu–Vandermonde summations give the pairings with a
monic polynomial basis, and hence the Wilson and continuous dual Hahn
orthogonality and diagonal norms. The moments also characterize the Wilson
polynomial up to its fixed leading coefficient, giving permutation invariance
on the positive real-part domain.
-/

public noncomputable section

open Complex Filter MeasureTheory Set Finset Polynomial DLMF.Hypergeometric
open DLMF.Gamma.WilsonIntegral
open scoped Real Nat Topology

namespace DLMF.OrthogonalPolynomials.WilsonOrthogonality

/-- The quadratic Newton polynomial for a given Gamma shift. -/
private def shiftPolynomial (a : ℂ) (k : ℕ) : ℂ[X] :=
  ∏ j ∈ Finset.range k, (X - C (-((a + j) ^ 2)))

/-- The quadratic Newton polynomial has degree equal to the number of factors. -/
private theorem natDegree_shiftPolynomial (a : ℂ) (k : ℕ) :
    (shiftPolynomial a k).natDegree = k := by
  rw [shiftPolynomial, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]

/-- Each quadratic Newton polynomial is monic. -/
private theorem monic_shiftPolynomial (a : ℂ) (k : ℕ) : (shiftPolynomial a k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

/-- The Newton polynomial is monic, so its top coefficient is one. -/
private theorem coeff_shiftPolynomial_self (a : ℂ) (k : ℕ) :
    (shiftPolynomial a k).coeff k = 1 := by
  calc
    _ = (shiftPolynomial a k).coeff (shiftPolynomial a k).natDegree :=
      congrArg ((shiftPolynomial a k).coeff) (natDegree_shiftPolynomial a k).symm
    _ = _ := by rw [coeff_natDegree, (monic_shiftPolynomial a k).leadingCoeff]

/-- The Newton factors evaluate to the quadratic product in the spectral variable. -/
private theorem eval_shiftPolynomial_eq_prod (a x : ℂ) (k : ℕ) :
    (shiftPolynomial a k).eval x = ∏ j ∈ Finset.range k, ((a + j) ^ 2 + x) := by
  rw [shiftPolynomial, eval_prod]
  simp only [eval_sub, eval_X, eval_C, sub_neg_eq_add, add_comm x]

/-- Evaluating a quadratic Newton polynomial on the spectral line gives a Pochhammer pair. -/
private theorem eval_shiftPolynomial (a : ℂ) (y : ℝ) (k : ℕ) :
    (shiftPolynomial a k).eval ((y : ℂ) ^ 2) =
      pochhammer (a + I * y) k * pochhammer (a - I * y) k := by
  have hprod (u v : ℂ) :
      pochhammer u k * pochhammer v k = ∏ j ∈ Finset.range k, (u + j) * (v + j) := by
    induction k with
    | zero => simp [pochhammer_zero]
    | succ k ih =>
      rw [pochhammer_succ, pochhammer_succ, Finset.prod_range_succ, ← ih]
      ring
  rw [shiftPolynomial, eval_prod, hprod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [eval_sub, eval_X, eval_C, sub_neg_eq_add]
  linear_combination (y : ℂ) ^ 2 * I_sq

/-- Gamma recurrence through a nonnegative integer shift in the right half-plane. -/
private theorem Gamma_add_nat_eq_mul {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    Gamma (z + n) = pochhammer z n * Gamma z := by
  apply (div_eq_iff (Gamma_ne_zero_of_re_pos hz)).mp
  exact Gamma_add_nat_div_Gamma_eq z (Complex.ne_neg_natCast_of_re_pos hz)

/-- Shifting the first two Gamma parameters accounts for the two Newton factors. -/
private theorem verticalWeight_shift_eq {r : ℕ} (tail : Fin r → ℂ) {a b : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (k m : ℕ) (y : ℝ) :
    verticalWeight (Matrix.vecCons (a + k) (Matrix.vecCons (b + m) tail)) y =
      (shiftPolynomial a k).eval ((y : ℂ) ^ 2) * (shiftPolynomial b m).eval ((y : ℂ) ^ 2) *
        verticalWeight (Matrix.vecCons a (Matrix.vecCons b tail)) y := by
  have ha₁ : 0 < (a + I * (y : ℂ)).re := by simpa [mul_re] using ha
  have ha₂ : 0 < (a - I * (y : ℂ)).re := by simpa [mul_re] using ha
  have hb₁ : 0 < (b + I * (y : ℂ)).re := by simpa [mul_re] using hb
  have hb₂ : 0 < (b - I * (y : ℂ)).re := by simpa [mul_re] using hb
  simp only [verticalWeight_eq, eval_shiftPolynomial, Fin.prod_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [show a + k + I * y = a + I * y + k by ring,
    show a + k - I * y = a - I * y + k by ring,
    show b + m + I * y = b + I * y + m by ring,
    show b + m - I * y = b - I * y + m by ring,
    Gamma_add_nat_eq_mul ha₁ k, Gamma_add_nat_eq_mul ha₂ k,
    Gamma_add_nat_eq_mul hb₁ m, Gamma_add_nat_eq_mul hb₂ m]
  ring

/-- The mass of the Wilson weight, in labelled parameter coordinates. -/
private def gammaMass (a b c d : ℂ) : ℂ :=
  4 * π * Gamma (a + b) * Gamma (a + c) * Gamma (a + d) *
    Gamma (b + c) * Gamma (b + d) * Gamma (c + d) / Gamma (a + b + c + d)

/-- The Wilson mass in terms of Gamma factors. -/
private theorem integral_verticalWeight_eq_gammaMass {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) :
    (∫ y : ℝ, verticalWeight ![a, b, c, d] y) = gammaMass a b c d := by
  have h := DLMF.Gamma.mellin_barnes_selberg (a := ![a,b,c,d]) (by
    intro i
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd)
  simp_rw [← verticalWeight_eq] at h
  have hπ : (4 * π : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  unfold gammaMass
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ] at h
  norm_num at h
  rw [show a + (b + (c + d)) = a + b + c + d by ring] at h
  let R := Gamma (a + b) * (Gamma (a + c) * Gamma (a + d)) *
    (Gamma (b + c) * Gamma (b + d) * Gamma (c + d)) / Gamma (a + b + c + d)
  have h' : (∫ y : ℝ, verticalWeight ![a, b, c, d] y) / (4 * π) = R := by
    convert h using 1
    ring
  rw [(div_eq_iff hπ).mp h']
  dsimp only [R]
  ring

/-- Shifting the first parameter expresses the mass as a quotient of rising factorials. -/
private theorem gammaMass_add_nat {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (k : ℕ) :
    gammaMass (a + k) b c d = gammaMass a b c d *
      (pochhammer (a + b) k * pochhammer (a + c) k * pochhammer (a + d) k /
        pochhammer (a + b + c + d) k) := by
  have h₁ : 0 < (a + b).re := by simp only [add_re]; linarith
  have h₂ : 0 < (a + c).re := by simp only [add_re]; linarith
  have h₃ : 0 < (a + d).re := by simp only [add_re]; linarith
  have h₄ : 0 < (a + b + c + d).re := by simp only [add_re]; linarith
  unfold gammaMass
  rw [show a + k + b + c + d = a + b + c + d + k by ring,
    show a + k + b = a + b + k by ring, show a + k + c = a + c + k by ring,
    show a + k + d = a + d + k by ring, Gamma_add_nat_eq_mul h₁ k, Gamma_add_nat_eq_mul h₂ k,
    Gamma_add_nat_eq_mul h₃ k, Gamma_add_nat_eq_mul h₄ k]
  ring

/-- The Wilson polynomial with the spectral variable represented as a polynomial. -/
private def wilsonPolynomial (a b c d : ℂ) (n : ℕ) : ℂ[X] :=
  C (pochhammer (a + b) n * pochhammer (a + c) n * pochhammer (a + d) n) *
    ∑ k ∈ Finset.range (n + 1),
      C (pochhammer (-(n : ℂ)) k * pochhammer (n + a + b + c + d - 1) k /
        (pochhammer (a + b) k * pochhammer (a + c) k * pochhammer (a + d) k * k.factorial)) *
      shiftPolynomial a k

/-- Evaluation of the polynomial representation agrees with the Wilson function. -/
private theorem eval_wilsonPolynomial (a b c d x : ℂ) (n : ℕ) :
    (wilsonPolynomial a b c d n).eval x = wilson a b c d n x := by
  simp only [wilsonPolynomial, wilson, eval_mul, eval_C, eval_finsetSum,
    eval_shiftPolynomial_eq_prod]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A linear combination of the first quadratic Newton polynomials has bounded degree. -/
private theorem natDegree_sum_shiftPolynomial_le (a A : ℂ) (c : ℕ → ℂ) (n : ℕ) :
    (C A * ∑ k ∈ Finset.range (n + 1), C (c k) * shiftPolynomial a k).natDegree ≤ n := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_C_mul_le _ _).trans (by
    rw [natDegree_shiftPolynomial]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- The coefficient of the highest degree in a sum of Newton polynomials comes from
the last summand. -/
private theorem coeff_sum_shiftPolynomial_self (a A : ℂ) (c : ℕ → ℂ) (n : ℕ) :
    (C A * ∑ k ∈ Finset.range (n + 1), C (c k) * shiftPolynomial a k).coeff n = A * c n := by
  simp only [coeff_C_mul, finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · rw [coeff_shiftPolynomial_self, mul_one]
  · intro k hk hkn
    have hk' : (shiftPolynomial a k).natDegree < n := by
      rw [natDegree_shiftPolynomial]
      exact lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    rw [coeff_eq_zero_of_natDegree_lt hk', mul_zero]
  · simp

/-- The Wilson polynomial has degree at most its index. -/
private theorem natDegree_wilsonPolynomial_le (a b c d : ℂ) (n : ℕ) :
    (wilsonPolynomial a b c d n).natDegree ≤ n :=
  natDegree_sum_shiftPolynomial_le a _ _ n

/-- The leading coefficient in the spectral variable is the top Pochhammer term. -/
private theorem coeff_wilsonPolynomial_self {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (n : ℕ) :
    (wilsonPolynomial a b c d n).coeff n =
      (-1 : ℂ) ^ n * pochhammer (n + a + b + c + d - 1) n := by
  have h₁ : 0 < (a + b).re := by simp only [add_re]; linarith
  have h₂ : 0 < (a + c).re := by simp only [add_re]; linarith
  have h₃ : 0 < (a + d).re := by simp only [add_re]; linarith
  have hP (z : ℂ) (hz : 0 < z.re) :=
    pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos hz) n
  unfold wilsonPolynomial
  rw [coeff_sum_shiftPolynomial_self, pochhammer_neg_coe_nat, Nat.descFactorial_self]
  field_simp [hP _ h₁, hP _ h₂, hP _ h₃, Nat.cast_ne_zero.mpr n.factorial_ne_zero]

/-- Every polynomial in the square of the ordinate is integrable against a Wilson weight. -/
private theorem integrable_eval_mul_verticalWeight {N : ℕ} (hN : 3 ≤ N) {A : Fin N → ℂ}
    (hA : ∀ i, 0 < (A i).re) (p : ℂ[X]) :
    Integrable fun y : ℝ => p.eval ((y : ℂ) ^ 2) * verticalWeight A y := by
  simp_rw [eval_eq_sum_range, sum_mul]
  apply integrable_finsetSum
  intro k _
  have hI := pow_ne_zero (2 * k) I_ne_zero
  refine ((integrable_verticalWeight_mul_pow hN hA (2 * k)).const_mul
    (p.coeff k / I ^ (2 * k))).congr (Eventually.of_forall fun y => ?_)
  change p.coeff k / I ^ (2 * k) * (verticalWeight A y * ((y : ℂ) * I) ^ (2 * k)) =
    p.coeff k * ((y : ℂ) ^ 2) ^ k * verticalWeight A y
  rw [← pow_mul, mul_pow]
  field_simp [hI]

/-- Integrating against the Wilson weight and a fixed polynomial is a linear functional
on polynomials in the square of the ordinate. -/
private def momentFunctional {N : ℕ} (hN : 3 ≤ N) {A : Fin N → ℂ}
    (hA : ∀ i, 0 < (A i).re) (q : ℂ[X]) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun p := ∫ y : ℝ, (q * p).eval ((y : ℂ) ^ 2) * verticalWeight A y
  map_add' p₁ p₂ := by
    simp_rw [mul_add, eval_add, add_mul]
    rw [integral_add (integrable_eval_mul_verticalWeight hN hA (q * p₁))
      (integrable_eval_mul_verticalWeight hN hA (q * p₂))]
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_C_mul, smul_eq_mul]
    simp_rw [eval_mul, eval_C]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by ring

/-- A functional annihilating the quadratic Newton polynomials of degrees below `n` is
determined on degree at most `n` by the top coefficient and the value on the `n`th polynomial. -/
private theorem linearMap_eq_coeff_mul_of_vanish (L : ℂ[X] →ₗ[ℂ] ℂ) (b : ℂ)
    {n : ℕ} (hL : ∀ k < n, L (shiftPolynomial b k) = 0) {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    L p = p.coeff n * L (shiftPolynomial b n) := by
  induction n generalizing p with
  | zero =>
    have hp' := eq_C_of_natDegree_le_zero hp
    have he : C (p.coeff 0) = p.coeff 0 • shiftPolynomial b 0 := by
      simp [shiftPolynomial, smul_eq_C_mul]
    conv_lhs => rw [hp', he]
    rw [map_smul, smul_eq_mul]
  | succ n ih =>
    let r := p - C (p.coeff (n + 1)) * shiftPolynomial b (n + 1)
    have hdeg : r.natDegree ≤ n + 1 := by
      have hB := (natDegree_C_mul_le (p.coeff (n + 1)) (shiftPolynomial b (n + 1))).trans_eq
        (natDegree_shiftPolynomial b (n + 1))
      simpa only [max_self] using natDegree_sub_le_of_le hp hB
    have hcoeff : r.coeff (n + 1) = 0 := by
      simp only [r, coeff_sub, coeff_C_mul, coeff_shiftPolynomial_self, mul_one, sub_self]
    have hr : r.natDegree ≤ n := by
      by_contra h
      have he : r.natDegree = n + 1 := by omega
      rw [← he, coeff_natDegree] at hcoeff
      rw [leadingCoeff_eq_zero.mp hcoeff, natDegree_zero] at he
      omega
    have hzero := ih (fun k hk => hL k (by omega)) hr
    rw [hL n (by omega), mul_zero] at hzero
    have he : p = r + p.coeff (n + 1) • shiftPolynomial b (n + 1) := by
      simp [r, smul_eq_C_mul]
    calc
      L p = L (r + p.coeff (n + 1) • shiftPolynomial b (n + 1)) := congrArg L he
      _ = _ := by rw [map_add, map_smul, hzero, zero_add, smul_eq_mul]

set_option maxHeartbeats 800000 in
/-- The Wilson polynomial pairing against the quadratic Newton polynomial is the
balanced terminating Pfaff–Saalschütz sum. -/
private theorem integral_wilson_mul_shiftPolynomial_eq {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (n m : ℕ) :
    (∫ y : ℝ, wilson a b c d n ((y : ℂ) ^ 2) *
      (shiftPolynomial b m).eval ((y : ℂ) ^ 2) * verticalWeight ![a, b, c, d] y) =
      gammaMass a (b + m) c d * (pochhammer (a + b) n * pochhammer (a + c) n *
        pochhammer (a + d) n) * (pochhammer (m - (n : ℂ) + 1) n * pochhammer (c + d) n /
          (pochhammer (a + b + c + d + m) n * pochhammer (1 - a - b - n) n)) := by
  let A : ℂ := pochhammer (a + b) n * pochhammer (a + c) n * pochhammer (a + d) n
  let P : ℂ := n + a + b + c + d - 1
  let Q : ℂ := a + b + m
  let S : ℂ := a + b + c + d + m
  let C₀ (k : ℕ) := pochhammer (-(n : ℂ)) k * pochhammer P k /
    (pochhammer (a + b) k * pochhammer (a + c) k * pochhammer (a + d) k * k.factorial)
  have hbm : 0 < (b + m).re := by simp only [add_re, natCast_re]; positivity
  have hA (k : ℕ) (i : Fin 4) : 0 < (![a + k, b + m, c, d] i).re := by
    have hak : 0 < (a + k).re := by simp only [add_re, natCast_re]; positivity
    fin_cases i <;> first | exact hak | exact hbm | exact hc | exact hd
  have hW (k : ℕ) : Integrable (verticalWeight ![a + k, b + m, c, d]) :=
    integrable_verticalWeight (by decide : 3 ≤ 4) (hA k)
  have hpoint (y : ℝ) :
      wilson a b c d n ((y : ℂ) ^ 2) * (shiftPolynomial b m).eval ((y : ℂ) ^ 2) *
          verticalWeight ![a, b, c, d] y =
        ∑ k ∈ Finset.range (n + 1), (A * C₀ k) * verticalWeight ![a + k, b + m, c, d] y := by
    rw [← eval_wilsonPolynomial, wilsonPolynomial, eval_mul, eval_C, eval_finsetSum,
      mul_sum, sum_mul, sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he := verticalWeight_shift_eq ![c, d] ha hb k m y
    change verticalWeight ![a + k, b + m, c, d] y = _ at he
    rw [eval_mul, eval_C, he]
    dsimp [A, C₀, P]
    ring
  have hP (z : ℂ) (hz : 0 < z.re) (k : ℕ) : pochhammer z k ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos hz) k
  have h₁ : 0 < (a + c).re := by simp only [add_re]; linarith
  have h₂ : 0 < (a + d).re := by simp only [add_re]; linarith
  have h₃ : 0 < (a + b).re := by simp only [add_re]; linarith
  have hS : 0 < S.re := by dsimp only [S]; simp only [add_re, natCast_re]; positivity
  have hD : 1 + P + Q - S - n = a + b := by dsimp [P, Q, S]; ring
  have hSP : S - P = (m : ℂ) - n + 1 := by dsimp [S, P]; ring
  have hSQ : S - Q = c + d := by dsimp [S, Q]; ring
  have hSPQ : S - P - Q = 1 - a - b - n := by dsimp [S, P, Q]; ring
  have hsa := pfaff_saalschutz n (a := P) (b := Q) (c := S)
    (Complex.ne_neg_natCast_of_re_pos hS) (by rw [hD]; exact hP _ h₃ n)
  rw [hD, hSPQ, hSP, hSQ] at hsa
  simp_rw [hpoint, integral_finsetSum _ (fun k _ => (hW k).const_mul _), integral_const_mul]
  have hmass (k : ℕ) : (∫ y : ℝ, verticalWeight ![a + k, b + m, c, d] y) =
      gammaMass a (b + m) c d * (pochhammer Q k * pochhammer (a + c) k *
        pochhammer (a + d) k / pochhammer S k) := by
    have hak : 0 < (a + k).re := by simp only [add_re, natCast_re]; positivity
    rw [integral_verticalWeight_eq_gammaMass hak hbm hc hd, gammaMass_add_nat ha hbm hc hd]
    dsimp [Q, S]
    rw [show a + (b + m) = a + b + m by ring,
      show a + b + m + c + d = a + b + c + d + m by ring]
  simp_rw [hmass]
  change _ = gammaMass a (b + m) c d * A *
    (pochhammer (m - (n : ℂ) + 1) n * pochhammer (c + d) n /
      (pochhammer S n * pochhammer (1 - a - b - n) n))
  rw [← hsa, mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp [A, C₀]
  field_simp [hP _ h₁ k, hP _ h₂ k, hP _ h₃ k, hP _ hS k]

/-- Pairings with each Newton polynomial of smaller degree vanish. -/
private theorem integral_wilson_mul_shiftPolynomial_eq_zero {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re)
    {n m : ℕ} (hm : m < n) :
    (∫ y : ℝ, wilson a b c d n ((y : ℂ) ^ 2) *
      (shiftPolynomial b m).eval ((y : ℂ) ^ 2) * verticalWeight ![a, b, c, d] y) = 0 := by
  rw [integral_wilson_mul_shiftPolynomial_eq ha hb hc hd n m]
  have harg : (m : ℂ) - n + 1 = -((n - (m + 1) : ℕ) : ℂ) := by
    push_cast [Nat.cast_sub (by omega : m + 1 ≤ n)]
    ring
  rw [harg, pochhammer_neg_nat_eq_zero (by omega), zero_mul, zero_div, mul_zero]

/-- The diagonal Wilson Gamma factors before multiplication by the polynomial's leading
Pochhammer coefficient. -/
private def diagonalGammaFactors (a b c d : ℂ) (n : ℕ) : ℂ :=
  4 * π * n.factorial * Gamma (n + a + b) * Gamma (n + a + c) *
    Gamma (n + a + d) * Gamma (n + b + c) * Gamma (n + b + d) *
      Gamma (n + c + d) / Gamma (a + b + c + d + 2 * n)

/-- The pairing with the Newton polynomial of the same degree gives the diagonal factors. -/
private theorem integral_wilson_mul_shiftPolynomial_self {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (n : ℕ) :
    (∫ y : ℝ, wilson a b c d n ((y : ℂ) ^ 2) *
      (shiftPolynomial b n).eval ((y : ℂ) ^ 2) * verticalWeight ![a, b, c, d] y) =
        (-1 : ℂ) ^ n * diagonalGammaFactors a b c d n := by
  have h₁ : 0 < (a + b).re := by simp only [add_re]; linarith
  have h₂ : 0 < (a + c).re := by simp only [add_re]; linarith
  have h₃ : 0 < (a + d).re := by simp only [add_re]; linarith
  have h₄ : 0 < (c + d).re := by simp only [add_re]; linarith
  have h₅ : 0 < (a + b + c + d + n).re := by simp only [add_re, natCast_re]; positivity
  have hP (z : ℂ) (hz : 0 < z.re) : pochhammer z n ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos hz) n
  have hneg : pochhammer (1 - a - b - n) n = (-1 : ℂ) ^ n * pochhammer (a + b) n := by
    rw [show 1 - a - b - (n : ℂ) = -(a + b + n - 1) by ring, DLMF.Gamma.pochhammer_neg_eq,
      show a + b + (n : ℂ) - 1 - n + 1 = a + b by ring]
  have hsign : (-1 : ℂ) ^ (n * 2) = 1 := by
    rw [Nat.mul_comm, pow_mul]
    norm_num
  rw [integral_wilson_mul_shiftPolynomial_eq ha hb hc hd n n, sub_self, zero_add,
    pochhammer_nat_one, hneg]
  unfold diagonalGammaFactors gammaMass
  rw [show a + b + c + d + 2 * (n : ℂ) = (a + b + c + d + n) + n by ring,
    Gamma_add_nat_eq_mul h₅ n,
    show a + (b + (n : ℂ)) + c + d = a + b + c + d + n by ring,
    show (n : ℂ) + a + b = a + (b + n) by ring,
    show (n : ℂ) + b + c = b + n + c by ring,
    show (n : ℂ) + b + d = b + n + d by ring,
    show (n : ℂ) + a + c = (a + c) + n by ring,
    show (n : ℂ) + a + d = (a + d) + n by ring,
    show (n : ℂ) + c + d = (c + d) + n by ring,
    Gamma_add_nat_eq_mul h₂ n, Gamma_add_nat_eq_mul h₃ n, Gamma_add_nat_eq_mul h₄ n]
  have hp : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hp, hP _ h₁, hP _ h₅, Gamma_ne_zero_of_re_pos h₅]
  ring_nf
  rw [hsign, mul_one]

/-- The moment functional evaluates the two polynomial factors pointwise. -/
private theorem momentFunctional_apply {N : ℕ} (hN : 3 ≤ N) {A : Fin N → ℂ}
    (hA : ∀ i, 0 < (A i).re) (q p : ℂ[X]) :
    momentFunctional hN hA q p =
      ∫ y : ℝ, q.eval ((y : ℂ) ^ 2) * p.eval ((y : ℂ) ^ 2) * verticalWeight A y := by
  change (∫ y : ℝ, (q * p).eval ((y : ℂ) ^ 2) * verticalWeight A y) = _
  simp only [eval_mul]

/-- Full-line Wilson orthogonality with the diagonal Gamma factors. -/
private theorem integral_wilson_mul_verticalWeight {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (m n : ℕ) :
    (∫ y : ℝ, wilson a b c d m ((y : ℂ) ^ 2) * wilson a b c d n ((y : ℂ) ^ 2) *
      verticalWeight ![a, b, c, d] y) =
      if m = n then pochhammer (n + a + b + c + d - 1) n *
        diagonalGammaFactors a b c d n else 0 := by
  classical
  have hA (i : Fin 4) : 0 < (![a, b, c, d] i).re := by
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
  have H (n : ℕ) : ∀ k < n, momentFunctional (by decide : 3 ≤ 4) hA
      (wilsonPolynomial a b c d n) (shiftPolynomial b k) = 0 := by
    intro k hk
    rw [momentFunctional_apply]
    simp_rw [eval_wilsonPolynomial]
    exact integral_wilson_mul_shiftPolynomial_eq_zero ha hb hc hd hk
  have hmain (i j : ℕ) (hij : i ≤ j) :=
    linearMap_eq_coeff_mul_of_vanish _ b (H j)
      ((natDegree_wilsonPolynomial_le a b c d i).trans hij)
  by_cases hmn : m ≤ n
  · have h := hmain m n hmn
    rw [momentFunctional_apply, momentFunctional_apply] at h
    simp_rw [eval_wilsonPolynomial] at h
    have he : (fun y : ℝ => wilson a b c d m ((y : ℂ) ^ 2) * wilson a b c d n ((y : ℂ) ^ 2) *
        verticalWeight ![a, b, c, d] y) = fun y : ℝ =>
          wilson a b c d n ((y : ℂ) ^ 2) * wilson a b c d m ((y : ℂ) ^ 2) *
            verticalWeight ![a, b, c, d] y := by funext y; rw [mul_comm (wilson a b c d m _)]
    rw [he, h]
    rcases hmn.lt_or_eq with hlt | rfl
    · rw [ite_eq_right hlt.ne, coeff_eq_zero_of_natDegree_lt
        ((natDegree_wilsonPolynomial_le _ _ _ _ _).trans_lt hlt), zero_mul]
    · rw [ite_eq_left rfl, coeff_wilsonPolynomial_self ha hb hc hd,
        integral_wilson_mul_shiftPolynomial_self ha hb hc hd]
      have hsign : ((-1 : ℂ) ^ m) ^ 2 = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      linear_combination (pochhammer (m + a + b + c + d - 1) m *
        diagonalGammaFactors a b c d m) * hsign
  · have hlt := lt_of_not_ge hmn
    have h := hmain n m hlt.le
    rw [momentFunctional_apply, momentFunctional_apply] at h
    simp_rw [eval_wilsonPolynomial] at h
    rw [ite_eq_right hlt.ne', h, coeff_eq_zero_of_natDegree_lt
      ((natDegree_wilsonPolynomial_le _ _ _ _ _).trans_lt hlt), zero_mul]

/-- For a tuple of real parameters, the vertical weight equals the squared norm
of the quotient with only positive imaginary shifts. -/
private theorem verticalWeight_ofReal_eq_norm_sq {N : ℕ} (a : Fin N → ℝ) (y : ℝ) :
    verticalWeight (fun i => (a i : ℂ)) y =
      (‖(∏ i, Gamma (a i + I * y)) / Gamma (2 * I * y)‖ ^ 2 : ℝ) := by
  have hp (t : ℝ) : Gamma (t + I * y) * Gamma (t - I * y) =
      (‖Gamma (t + I * y)‖ : ℂ) ^ 2 := by
    rw [← DLMF.Gamma.Gamma_mul_Gamma_conj]
    congr 2
    simp only [map_add, map_mul, conj_ofReal, conj_I, neg_mul]
    ring
  have hden : Gamma (2 * I * y) * Gamma (-2 * I * y) =
      (‖Gamma (2 * I * y)‖ : ℂ) ^ 2 := by
    rw [← DLMF.Gamma.Gamma_mul_Gamma_conj]
    congr 2
    simp only [map_mul, map_ofNat, conj_I, conj_ofReal]
    ring
  rw [verticalWeight_eq, hden, norm_div, div_pow]
  simp only [hp, norm_prod, Finset.prod_pow, ofReal_pow, ofReal_div, ofReal_prod]

/-- For real parameters the vertical Wilson weight is the squared norm
of the Gamma quotient in the real orthogonality formula. -/
theorem verticalWeight_eq_norm_sq (a b c d y : ℝ) :
    verticalWeight ![(a : ℂ), b, c, d] y =
      (‖Gamma (a + I * y) * Gamma (b + I * y) * Gamma (c + I * y) * Gamma (d + I * y) /
        Gamma (2 * I * y)‖ ^ 2 : ℝ) := by
  have h : (fun i : Fin 4 => ((![a,b,c,d] i : ℝ) : ℂ)) = ![(a : ℂ), b, c, d] := by
    funext i
    fin_cases i <;> rfl
  rw [← h, verticalWeight_ofReal_eq_norm_sq]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    mul_one, mul_assoc]

/-- The vertical Wilson weight is even in the ordinate. -/
private theorem verticalWeight_even {N : ℕ} (a : Fin N → ℂ) (y : ℝ) :
    verticalWeight a (-y) = verticalWeight a y := by
  simp only [verticalWeight_eq, ofReal_neg]
  rw [show I * -(y : ℂ) = -(I * y) by ring, show 2 * I * -(y : ℂ) = -2 * I * y by ring,
    show -2 * I * -(y : ℂ) = 2 * I * y by ring,
    mul_comm (Gamma (-2 * I * y)) (Gamma (2 * I * y))]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← sub_eq_add_neg, sub_neg_eq_add, mul_comm]

/-- An even integrable complex function has twice its positive half-line integral as total mass. -/
private theorem integral_eq_two_mul_integral_pos {f : ℝ → ℂ} (hf : Integrable f)
    (he : ∀ x, f (-x) = f x) :
    (∫ x : ℝ, f x) = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := 0),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn,
    ← neg_zero, ← integral_comp_neg_Ioi]
  simp only [he, neg_zero, two_mul]

/-- Orthogonality and diagonal norms for the Wilson polynomials with complex parameters
of positive real part, for integration on the positive half-axis. -/
theorem integral_Ioi_wilson_mul_verticalWeight {a b c d : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) (m n : ℕ) :
    (∫ y : ℝ in Set.Ioi 0,
      wilson a b c d m ((y : ℂ) ^ 2) * wilson a b c d n ((y : ℂ) ^ 2) *
        verticalWeight ![a, b, c, d] y) =
      if m = n then
        2 * π * n.factorial * pochhammer (n + a + b + c + d - 1) n *
          Gamma (n + a + b) * Gamma (n + a + c) *
          Gamma (n + a + d) * Gamma (n + b + c) *
          Gamma (n + b + d) * Gamma (n + c + d) /
          Gamma (a + b + c + d + 2 * n)
      else 0 := by
  have hA (i : Fin 4) : 0 < (![a, b, c, d] i).re := by
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
  let f (y : ℝ) := wilson a b c d m ((y : ℂ) ^ 2) * wilson a b c d n ((y : ℂ) ^ 2) *
    verticalWeight ![a, b, c, d] y
  have hI : Integrable f := by
    have h := integrable_eval_mul_verticalWeight (by decide : 3 ≤ 4) hA
      (wilsonPolynomial a b c d m * wilsonPolynomial a b c d n)
    simpa only [f, eval_mul, eval_wilsonPolynomial] using h
  have he (y : ℝ) : f (-y) = f y := by
    simp only [f, ofReal_neg, neg_sq, verticalWeight_even]
  have h := integral_wilson_mul_verticalWeight ha hb hc hd m n
  change (∫ y : ℝ, f y) = _ at h
  rw [integral_eq_two_mul_integral_pos hI he] at h
  change (∫ y : ℝ in Set.Ioi 0, f y) = _
  split_ifs at h ⊢ with hx
  · unfold diagonalGammaFactors at h
    linear_combination h / 2
  · linear_combination h / 2

/-- The continuous dual Hahn polynomial in the square of the ordinate. -/
private def continuousDualHahnPolynomial (a b c : ℂ) (n : ℕ) : ℂ[X] :=
  C (pochhammer (a + b) n * pochhammer (a + c) n) *
    ∑ k ∈ Finset.range (n + 1),
      C (pochhammer (-(n : ℂ)) k /
        (pochhammer (a + b) k * pochhammer (a + c) k * k.factorial)) * shiftPolynomial a k

/-- Evaluation of the polynomial representation gives the continuous dual Hahn function. -/
private theorem eval_continuousDualHahnPolynomial (a b c x : ℂ) (n : ℕ) :
    (continuousDualHahnPolynomial a b c n).eval x = continuousDualHahn a b c n x := by
  simp only [continuousDualHahnPolynomial, continuousDualHahn, eval_mul, eval_C, eval_finsetSum,
    eval_shiftPolynomial_eq_prod]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The continuous dual Hahn polynomial has degree at most its index. -/
private theorem natDegree_continuousDualHahnPolynomial_le (a b c : ℂ) (n : ℕ) :
    (continuousDualHahnPolynomial a b c n).natDegree ≤ n :=
  natDegree_sum_shiftPolynomial_le a _ _ n

/-- The coefficient of degree `n` is `(-1)^n`. -/
private theorem coeff_continuousDualHahnPolynomial_self {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (n : ℕ) :
    (continuousDualHahnPolynomial a b c n).coeff n = (-1 : ℂ) ^ n := by
  have h₁ : 0 < (a + b).re := by simp only [add_re]; linarith
  have h₂ : 0 < (a + c).re := by simp only [add_re]; linarith
  have hP (z : ℂ) (hz : 0 < z.re) :=
    pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos hz) n
  unfold continuousDualHahnPolynomial
  rw [coeff_sum_shiftPolynomial_self, pochhammer_neg_coe_nat, Nat.descFactorial_self]
  field_simp [hP _ h₁, hP _ h₂, Nat.cast_ne_zero.mpr n.factorial_ne_zero]

/-- The mass of the continuous dual Hahn weight in Gamma factors. -/
private def dualHahnGammaMass (a b c : ℂ) : ℂ :=
  4 * π * (Gamma (a + b) * Gamma (a + c) * Gamma (b + c))

/-- The continuous dual Hahn pairing with the Newton basis is the terminating
Chu–Vandermonde sum. -/
private theorem integral_continuousDualHahn_mul_shiftPolynomial_eq {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (n m : ℕ) :
    (∫ y : ℝ, continuousDualHahn a b c n ((y : ℂ) ^ 2) *
      (shiftPolynomial b m).eval ((y : ℂ) ^ 2) * verticalWeight ![a, b, c] y) =
      dualHahnGammaMass a (b + m) c * pochhammer (a + c) n * pochhammer (-(m : ℂ)) n := by
  let A : ℂ := pochhammer (a + b) n * pochhammer (a + c) n
  let Q : ℂ := a + b + m
  let C₀ (k : ℕ) := pochhammer (-(n : ℂ)) k /
    (pochhammer (a + b) k * pochhammer (a + c) k * k.factorial)
  have hbm : 0 < (b + m).re := by simp only [add_re, natCast_re]; positivity
  have hak (k : ℕ) : 0 < (a + k).re := by simp only [add_re, natCast_re]; positivity
  have hA (k : ℕ) (i : Fin 3) : 0 < (![a + k, b + m, c] i).re := by
    fin_cases i <;> first | exact hak k | exact hbm | exact hc
  have hW (k : ℕ) : Integrable (verticalWeight ![a + k, b + m, c]) :=
    integrable_verticalWeight (by decide : 3 ≤ 3) (hA k)
  have hpoint (y : ℝ) :
      continuousDualHahn a b c n ((y : ℂ) ^ 2) * (shiftPolynomial b m).eval ((y : ℂ) ^ 2) *
          verticalWeight ![a, b, c] y =
        ∑ k ∈ Finset.range (n + 1), (A * C₀ k) * verticalWeight ![a + k, b + m, c] y := by
    rw [← eval_continuousDualHahnPolynomial, continuousDualHahnPolynomial, eval_mul, eval_C,
      eval_finsetSum, mul_sum, sum_mul, sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he := verticalWeight_shift_eq ![c] ha hb k m y
    change verticalWeight ![a + k, b + m, c] y = _ at he
    rw [eval_mul, eval_C, he]
    dsimp [A, C₀]
    ring
  have h₁ : 0 < (a + b).re := by simp only [add_re]; linarith
  have h₂ : 0 < (a + c).re := by simp only [add_re]; linarith
  have h₃ : 0 < (a + (b + m : ℂ)).re := by
    rw [add_re]
    exact add_pos ha hbm
  have hP (z : ℂ) (hz : 0 < z.re) (k : ℕ) : pochhammer z k ≠ 0 :=
    pochhammer_ne_zero_of_not_neg_nat (Complex.ne_neg_natCast_of_re_pos hz) k
  have hchu := chu_vandermonde n (b := Q) (c := a + b) (Complex.ne_neg_natCast_of_re_pos h₁)
  rw [ordinaryHypergeometric_eq_sum_neg_nat] at hchu
  simp only [gaussHypergeometricCoeff, one_pow, mul_one, show a + b - Q = -(m : ℂ) by
    dsimp [Q]; ring] at hchu
  simp_rw [hpoint, integral_finsetSum _ (fun k _ => (hW k).const_mul _), integral_const_mul]
  have hmass (k : ℕ) : (∫ y : ℝ, verticalWeight ![a + k, b + m, c] y) =
      dualHahnGammaMass a (b + m) c * (pochhammer Q k * pochhammer (a + c) k) := by
    rw [integral_verticalWeight_three_parameter (hak k) hbm hc, dualHahnGammaMass,
      show a + k + (b + m : ℂ) = (a + (b + m : ℂ)) + k by ring,
      show a + k + c = a + c + k by ring, Gamma_add_nat_eq_mul h₂ k,
      Gamma_add_nat_eq_mul h₃ k]
    rw [show a + (b + (m : ℂ)) = Q by dsimp [Q]; ring]
    ring
  simp_rw [hmass]
  calc
    _ = dualHahnGammaMass a (b + m) c * A *
      ∑ k ∈ Finset.range (n + 1), pochhammer (-(n : ℂ)) k * pochhammer Q k /
        (pochhammer (a + b) k * k.factorial) := by
      rw [mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [A, C₀]
      field_simp [hP _ h₂ k]
    _ = _ := by
      rw [hchu]
      dsimp [A]
      field_simp [hP _ h₁ n]

/-- The diagonal Gamma mass of the continuous dual Hahn polynomial of degree `n`. -/
private def dualHahnDiagonal (a b c : ℂ) (n : ℕ) : ℂ :=
  4 * π * n.factorial * Gamma (n + a + b) * Gamma (n + a + c) * Gamma (n + b + c)

/-- Full-line continuous dual Hahn orthogonality and norms. -/
private theorem integral_continuousDualHahn_mul_verticalWeight {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (m n : ℕ) :
    (∫ y : ℝ, continuousDualHahn a b c m ((y : ℂ) ^ 2) *
      continuousDualHahn a b c n ((y : ℂ) ^ 2) * verticalWeight ![a, b, c] y) =
      if m = n then dualHahnDiagonal a b c n else 0 := by
  classical
  have hA (i : Fin 3) : 0 < (![a, b, c] i).re := by
    fin_cases i <;> first | exact ha | exact hb | exact hc
  have H (n : ℕ) : ∀ k < n, momentFunctional (by decide : 3 ≤ 3) hA
      (continuousDualHahnPolynomial a b c n) (shiftPolynomial b k) = 0 := by
    intro k hk
    rw [momentFunctional_apply]
    simp_rw [eval_continuousDualHahnPolynomial]
    rw [integral_continuousDualHahn_mul_shiftPolynomial_eq ha hb hc,
      pochhammer_neg_nat_eq_zero hk, mul_zero]
  have hmain (i j : ℕ) (hij : i ≤ j) :=
    linearMap_eq_coeff_mul_of_vanish _ b (H j)
      ((natDegree_continuousDualHahnPolynomial_le a b c i).trans hij)
  by_cases hmn : m ≤ n
  · have h := hmain m n hmn
    rw [momentFunctional_apply, momentFunctional_apply] at h
    simp_rw [eval_continuousDualHahnPolynomial] at h
    have he : (fun y : ℝ => continuousDualHahn a b c m ((y : ℂ) ^ 2) *
        continuousDualHahn a b c n ((y : ℂ) ^ 2) * verticalWeight ![a, b, c] y) = fun y : ℝ =>
          continuousDualHahn a b c n ((y : ℂ) ^ 2) *
            continuousDualHahn a b c m ((y : ℂ) ^ 2) * verticalWeight ![a, b, c] y := by
      funext y
      rw [mul_comm (continuousDualHahn a b c m _)]
    rw [he, h]
    rcases hmn.lt_or_eq with hlt | rfl
    · rw [ite_eq_right hlt.ne, coeff_eq_zero_of_natDegree_lt
        ((natDegree_continuousDualHahnPolynomial_le _ _ _ _).trans_lt hlt), zero_mul]
    · rw [ite_eq_left rfl, coeff_continuousDualHahnPolynomial_self ha hb hc,
        integral_continuousDualHahn_mul_shiftPolynomial_eq ha hb hc,
        pochhammer_neg_coe_nat, Nat.descFactorial_self]
      have hs : (-1 : ℂ) ^ (m * 2) = 1 := by rw [Nat.mul_comm, pow_mul]; norm_num
      have hpos : 0 < (a + c).re := by simp only [add_re]; linarith
      unfold dualHahnDiagonal dualHahnGammaMass
      rw [show (m : ℂ) + a + b = a + (b + m) by ring,
        show (m : ℂ) + a + c = a + c + m by ring,
        show (m : ℂ) + b + c = b + m + c by ring, Gamma_add_nat_eq_mul hpos m]
      ring_nf
      rw [hs, mul_one]
  · have hlt := lt_of_not_ge hmn
    have h := hmain n m hlt.le
    rw [momentFunctional_apply, momentFunctional_apply] at h
    simp_rw [eval_continuousDualHahnPolynomial] at h
    rw [ite_eq_right hlt.ne', h, coeff_eq_zero_of_natDegree_lt
      ((natDegree_continuousDualHahnPolynomial_le _ _ _ _).trans_lt hlt), zero_mul]

/-- For real parameters the vertical continuous dual Hahn weight equals the squared norm
of the Gamma quotient in the real orthogonality formula. -/
theorem verticalWeight_three_parameter_eq_norm_sq (a b c y : ℝ) :
    verticalWeight ![(a : ℂ), b, c] y =
      (‖Gamma (a + I * y) * Gamma (b + I * y) * Gamma (c + I * y) /
        Gamma (2 * I * y)‖ ^ 2 : ℝ) := by
  have h : (fun i : Fin 3 => ((![a,b,c] i : ℝ) : ℂ)) = ![(a : ℂ), b, c] := by
    funext i
    fin_cases i <;> rfl
  rw [← h, verticalWeight_ofReal_eq_norm_sq]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    mul_one, mul_assoc]

/-- Continuous dual Hahn orthogonality and diagonal norms for complex parameters of positive
real part, on the positive half-axis. -/
theorem integral_Ioi_continuousDualHahn_mul_verticalWeight {a b c : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hc : 0 < c.re) (m n : ℕ) :
    (∫ y : ℝ in Set.Ioi 0,
      continuousDualHahn a b c m ((y : ℂ) ^ 2) * continuousDualHahn a b c n ((y : ℂ) ^ 2) *
        verticalWeight ![a, b, c] y) =
      if m = n then n.factorial * 2 * π * Gamma (n + a + b) * Gamma (n + a + c) *
        Gamma (n + b + c) else 0 := by
  have hA (i : Fin 3) : 0 < (![a, b, c] i).re := by
    fin_cases i <;> first | exact ha | exact hb | exact hc
  let f (y : ℝ) := continuousDualHahn a b c m ((y : ℂ) ^ 2) *
    continuousDualHahn a b c n ((y : ℂ) ^ 2) * verticalWeight ![a, b, c] y
  have hI : Integrable f := by
    have h := integrable_eval_mul_verticalWeight (by decide : 3 ≤ 3) hA
      (continuousDualHahnPolynomial a b c m * continuousDualHahnPolynomial a b c n)
    simpa only [f, eval_mul, eval_continuousDualHahnPolynomial] using h
  have he (y : ℝ) : f (-y) = f y := by
    simp only [f, ofReal_neg, neg_sq, verticalWeight_even]
  have h := integral_continuousDualHahn_mul_verticalWeight ha hb hc m n
  change (∫ y : ℝ, f y) = _ at h
  rw [integral_eq_two_mul_integral_pos hI he] at h
  change (∫ y : ℝ in Set.Ioi 0, f y) = _
  split_ifs at h ⊢ with hx
  · unfold dualHahnDiagonal at h
    linear_combination h / 2
  · linear_combination h / 2

/-- The Wilson polynomial is invariant under parameter permutations in the positive
real-part domain, where its orthogonality characterizes the polynomial. -/
theorem wilson_parameter_permutation_of_re_pos (u : Fin 4 → ℂ) (σ : Equiv.Perm (Fin 4))
    (hu : ∀ i, 0 < (u i).re) (n : ℕ) (x : ℂ) :
    wilson (u (σ 0)) (u (σ 1)) (u (σ 2)) (u (σ 3)) n x =
      wilson (u 0) (u 1) (u 2) (u 3) n x := by
  let v : Fin 4 → ℂ := u ∘ σ
  have hv (i : Fin 4) : 0 < (v i).re := hu (σ i)
  let U : Fin 4 → ℂ := ![u 0, u 1, u 2, u 3]
  let V : Fin 4 → ℂ := ![v 0, v 1, v 2, v 3]
  have hU : U = u := by funext i; fin_cases i <;> rfl
  have hV : V = v := by funext i; fin_cases i <;> rfl
  have hUpos (i : Fin 4) : 0 < (U i).re := hU ▸ hu i
  have hVpos (i : Fin 4) : 0 < (V i).re := hV ▸ hv i
  have hWeight (y : ℝ) : verticalWeight V y = verticalWeight U y := by
    rw [hU, hV, verticalWeight_eq, verticalWeight_eq]
    congr 1
    exact Equiv.prod_comp σ fun i => Gamma (u i + I * y) * Gamma (u i - I * y)
  let P (k : ℕ) := wilsonPolynomial (u 0) (u 1) (u 2) (u 3) k
  let Q (k : ℕ) := wilsonPolynomial (v 0) (v 1) (v 2) (v 3) k
  let r := P n - Q n
  have hdeg : r.natDegree ≤ n := by
    simpa only [max_self] using natDegree_sub_le_of_le
      (natDegree_wilsonPolynomial_le (u 0) (u 1) (u 2) (u 3) n)
      (natDegree_wilsonPolynomial_le (v 0) (v 1) (v 2) (v 3) n)
  have hcoeff : r.coeff n = 0 := by
    have hsum : v 0 + v 1 + v 2 + v 3 = u 0 + u 1 + u 2 + u 3 := by
      simpa only [v, Function.comp_apply, Fin.sum_univ_four, add_assoc] using
        Equiv.sum_comp σ u
    simp only [r, P, Q, coeff_sub, coeff_wilsonPolynomial_self (hu 0) (hu 1) (hu 2) (hu 3),
      coeff_wilsonPolynomial_self (hv 0) (hv 1) (hv 2) (hv 3)]
    rw [show (n : ℂ) + v 0 + v 1 + v 2 + v 3 = n + (v 0 + v 1 + v 2 + v 3) by ring,
      hsum, show (n : ℂ) + (u 0 + u 1 + u 2 + u 3) = n + u 0 + u 1 + u 2 + u 3 by ring,
      sub_self]
  have hr : r = 0 := by
    by_contra hzero
    let k := r.natDegree
    have hk : k < n := by
      refine lt_of_le_of_ne hdeg fun he => ?_
      rw [← he, coeff_natDegree] at hcoeff
      exact hzero (leadingCoeff_eq_zero.mp hcoeff)
    let L := momentFunctional (by decide : 3 ≤ 4) hUpos (P k)
    let M := momentFunctional (by decide : 3 ≤ 4) hVpos (Q n)
    have hL (i : ℕ) (hi : i < k) : L (shiftPolynomial (u 1) i) = 0 := by
      simp only [L, P, momentFunctional_apply, eval_wilsonPolynomial]
      exact integral_wilson_mul_shiftPolynomial_eq_zero (hu 0) (hu 1) (hu 2) (hu 3) hi
    have hM (i : ℕ) (hi : i < n) : M (shiftPolynomial (v 1) i) = 0 := by
      simp only [M, Q, momentFunctional_apply, eval_wilsonPolynomial]
      exact integral_wilson_mul_shiftPolynomial_eq_zero (hv 0) (hv 1) (hv 2) (hv 3) hi
    have hL₁ : L (P n) = 0 := by
      simp only [L, P, momentFunctional_apply, eval_wilsonPolynomial]
      rw [integral_wilson_mul_verticalWeight (hu 0) (hu 1) (hu 2) (hu 3) k n, ite_eq_right hk.ne]
    have hMP : M (P k) = 0 := by
      have hp : (P k).natDegree < n :=
        (natDegree_wilsonPolynomial_le (u 0) (u 1) (u 2) (u 3) k).trans_lt hk
      rw [linearMap_eq_coeff_mul_of_vanish _ _ hM hp.le, coeff_eq_zero_of_natDegree_lt hp, zero_mul]
    have hL₂ : L (Q n) = 0 := by
      rw [← hMP]
      simp only [L, M, momentFunctional_apply]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp only
        rw [hWeight, mul_comm ((P k).eval _)]
    have hLR : L r = 0 := by
      change L (P n - Q n) = 0
      rw [map_sub, hL₁, hL₂, sub_self]
    have hLt : L (shiftPolynomial (u 1) k) ≠ 0 := by
      simp only [L, P, momentFunctional_apply, eval_wilsonPolynomial]
      rw [integral_wilson_mul_shiftPolynomial_self (hu 0) (hu 1) (hu 2) (hu 3)]
      apply mul_ne_zero (pow_ne_zero _ (by norm_num))
      unfold diagonalGammaFactors
      apply div_ne_zero
      · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))
            (Nat.cast_ne_zero.mpr k.factorial_ne_zero)) ?_) ?_) ?_) ?_) ?_) ?_ <;>
          apply Gamma_ne_zero_of_re_pos <;> simp only [add_re, natCast_re] <;>
          linarith [hu 0, hu 1, hu 2, hu 3, Nat.cast_nonneg (α := ℝ) k]
      · apply Gamma_ne_zero_of_re_pos
        simp only [add_re, natCast_re, mul_re, re_ofNat, im_ofNat, natCast_im, mul_zero,
          sub_zero]
        linarith [hu 0, hu 1, hu 2, hu 3, Nat.cast_nonneg (α := ℝ) k]
    rw [linearMap_eq_coeff_mul_of_vanish _ _ hL (le_refl k)] at hLR
    have hc := (mul_eq_zero.mp hLR).resolve_right hLt
    rw [coeff_natDegree] at hc
    exact hzero (leadingCoeff_eq_zero.mp hc)
  have he : P n = Q n := sub_eq_zero.mp hr
  have h := congrArg (Polynomial.eval x) he.symm
  simpa only [P, Q, v, Function.comp_apply, eval_wilsonPolynomial] using h

end DLMF.OrthogonalPolynomials.WilsonOrthogonality
