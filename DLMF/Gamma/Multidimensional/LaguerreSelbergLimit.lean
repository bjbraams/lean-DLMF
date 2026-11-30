/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import TauCeti.Analysis.SpecialFunctions.Pow.Complex

import DLMF.Selberg.ContinuationAndAomoto
public import Dirichlet.Beta.Complex.Integral
public import DLMF.Selberg.Basic.Parameters
public import DLMF.Selberg.Basic.Integrands
import DLMF.Gamma.Asymptotics.Stirling
import DLMF.Selberg.DimensionAndParameters
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Dirichlet integrals and the Laguerre limit of the Selberg integral

Dirichlet's simplex integrals (DLMF 5.14.1–5.14.2) and the Laguerre form of the Selberg integral
(DLMF 5.14.5), obtained from Aomoto's integral by scaling, replacing `e^{-x}` by `(1 - x/N)^N`,
and passing to the limit by dominated convergence.

## Main definitions

* `vandermonde`: the Vandermonde product `Δ`, DLMF 5.14.3.
* `lagIntegrand`, `lagApprox`: the integrand of 5.14.5 and its polynomial approximants.

## Main results

* `dirichlet_simplex`, `dirichlet_simplex_full`: Dirichlet's integrals, DLMF 5.14.1–5.14.2.
* `tendsto_integral_lagApprox`: convergence of the integrals of the Laguerre approximants.
* `selberg_laguerrePolynomialL`: the Laguerre form of the Selberg integral, DLMF 5.14.5.


## References

See `DLMF.Gamma.Multidimensional` for the overview of DLMF §5.14.

## Upstream results

The power algebra uses `TauCeti.ofReal_prod_cpow` from
`TauCeti.Analysis.SpecialFunctions.Pow.Complex`.
-/

public section

open Complex MeasureTheory

open scoped Real

noncomputable section

namespace DLMF.Gamma

/-- Vandermonde product, DLMF 5.14.3. -/
@[expose,
  dlmf 5.14.E3]
def vandermonde {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if i.val < j.val then t i - t j else 1

/-- The open simplex `(0, ∞)ⁿ ∩ {∑ tᵢ ≤ 1}` agrees a.e. with the closed solid simplex. -/
theorem openSimplex_ae_eq_mvBetaSimplex (n : ℕ) :
    ((Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ)) ∩ {t : Fin n → ℝ | ∑ i, t i ≤ 1} :
      Set (Fin n → ℝ)) =ᵐ[volume] Complex.mvBetaSimplex n := by
  have hN : ∀ᵐ x : Fin n → ℝ, ∀ i, x i ≠ 0 := by
    rw [ae_all_iff]
    intro i
    refine measure_mono_null (fun x hx => ?_) ((volume_pi (ι := Fin n) (α := fun _ => ℝ)).symm ▸
      Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i 0)
    simpa using hx
  filter_upwards [hN] with x hx
  simp only [Complex.mvBetaSimplex]
  change x ∈ (Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ)) ∩ {t | ∑ i, t i ≤ 1} ↔
    (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1
  simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Ioi, true_implies,
    Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨fun i => (h.1 i).le, h.2⟩,
    fun h => ⟨fun i => lt_of_le_of_ne (h.1 i) (hx i).symm, h.2⟩⟩

/-- DLMF 5.14.1, Dirichlet's integral: `∫_{tᵢ>0, ∑tᵢ≤1} ∏ tᵢ^(zᵢ-1) dt = ∏ Γ(zᵢ) / Γ(1 + ∑ zᵢ)` for
`Re zᵢ > 0`. -/
@[dlmf 5.14.E1]
theorem dirichlet_simplex {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, 0 < (z i).re) :
    ∫ t : Fin n → ℝ in
        (Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ)) ∩ {t | ∑ i, t i ≤ 1},
        ∏ i : Fin n, (t i : ℂ) ^ (z i - 1) =
      (∏ i : Fin n, Complex.Gamma (z i)) / Complex.Gamma (1 + ∑ i, z i) := by
  rw [setIntegral_congr_set (openSimplex_ae_eq_mvBetaSimplex n)]
  have h := Complex.mvBetaIntegralOne_eq_mvBeta hz
  rw [Complex.mvBetaIntegralOne, Complex.mvBeta] at h
  rw [h, Fin.prod_univ_succ, Fin.sum_univ_succ]
  simp

/-- DLMF 5.14.2: `∫_{tᵢ>0, ∑tᵢ≤1} (1 - ∑ tᵢ)^(z_{n+1}-1) ∏ tᵢ^(zᵢ-1) dt = ∏_{i≤n+1} Γ(zᵢ) / Γ(∑ zᵢ)`
for `Re zᵢ > 0`. -/
@[dlmf 5.14.E2]
theorem dirichlet_simplex_full {n : ℕ} (z : Fin (n + 1) → ℂ)
    (hz : ∀ i, 0 < (z i).re) :
    ∫ t : Fin n → ℝ in
        (Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ)) ∩ {t | ∑ i, t i ≤ 1},
        (1 - ∑ i, (t i : ℂ)) ^ (z ⟨n, Nat.lt_succ_self n⟩ - 1) *
          ∏ i : Fin n, (t i : ℂ) ^ (z i.castSucc - 1) =
      (∏ i : Fin (n + 1), Complex.Gamma (z i)) / Complex.Gamma (∑ i, z i) := by
  rw [setIntegral_congr_set (openSimplex_ae_eq_mvBetaSimplex n)]
  have h := Complex.mvBetaIntegral_eq_mvBeta (b₀ := z (Fin.last n))
    (b := fun i => z i.castSucc) (hz _) (fun i => hz _)
  rw [Complex.mvBetaIntegral, Complex.mvBeta] at h
  push_cast at h
  rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, h,
    Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring_nf

section LaguerreLimit

/-! ### Laguerre–Selberg integral as a limit of Aomoto's integral

With `b = N + 1` and the substitution `t = x/N`, Aomoto's integral becomes an integral of
`(1 - x/N)^N`-weights over `(0, N]ⁿ`; dominated convergence gives the Laguerre integral, and
the Gamma-ratio asymptotics `Γ(N+p)/Γ(N+q) ~ N^{p-q}` give its value. -/

open Set Filter
open scoped Topology

/-! ### Scaling lemmas -/

/-- Scaling `x = L t` on the box `(0, L]ⁿ`: `∫_{(0,L]ⁿ} g = Lⁿ ∫_{(0,1]ⁿ} g(L t) dt`. -/
theorem integral_pi_Ioc_scale {n : ℕ} (g : (Fin n → ℝ) → ℂ) {L : ℝ} (hL : 0 < L) :
    ∫ x in Set.pi Set.univ (fun _ => Ioc (0 : ℝ) L), g x =
      (L : ℂ) ^ n * ∫ t in Set.pi Set.univ (fun _ => Ioc (0 : ℝ) 1), g (L • t) := by
  have hmem : ∀ t : Fin n → ℝ, L • t ∈ Set.pi Set.univ (fun _ => Ioc (0 : ℝ) L) ↔
      t ∈ Set.pi Set.univ (fun _ => Ioc (0 : ℝ) 1) := by
    intro t
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc, Pi.smul_apply, smul_eq_mul]
    refine forall_congr' fun i => ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨pos_of_mul_pos_right h1 hL.le, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_pos hL h1, by nlinarith⟩
  have h := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure (Fin n → ℝ)))
    ((Set.pi Set.univ (fun _ => Ioc (0 : ℝ) L)).indicator g) L
  rw [Module.finrank_fin_fun] at h
  have hind : (fun t : Fin n → ℝ => (Set.pi Set.univ (fun _ => Ioc (0 : ℝ) L)).indicator g
      (L • t)) = (Set.pi Set.univ (fun _ => Ioc (0 : ℝ) 1)).indicator (fun t => g (L • t)) := by
    ext t
    by_cases ht : t ∈ Set.pi Set.univ (fun _ => Ioc (0 : ℝ) 1)
    · rw [Set.indicator_of_mem ((hmem t).mpr ht), Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (fun h => ht ((hmem t).mp h)), Set.indicator_of_notMem ht]
  rw [hind, integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioc),
    integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] at h
  rw [h, abs_of_pos (inv_pos.mpr (pow_pos hL n)), Complex.real_smul]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n (by exact_mod_cast hL.ne')), one_mul]

/-! ### Power algebra -/

/-- `(x^k)^w = x^(k w)` for `x > 0`. -/
theorem ofReal_pow_cpow {x : ℝ} (hx : 0 < x) (k : ℕ) (w : ℂ) :
    ((x ^ k : ℝ) : ℂ) ^ w = (x : ℂ) ^ ((k : ℂ) * w) := by
  rw [Complex.ofReal_pow, ← Complex.cpow_natCast, ← Complex.cpow_mul]
  · rw [← Complex.ofReal_log hx.le, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_im]; linarith [Real.pi_pos]
  · rw [← Complex.ofReal_log hx.le, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_im]; linarith [Real.pi_pos]

/-- `∏_{i<j} x = x^(n(n-1)/2)`. -/
theorem prod_ite_lt_const {n : ℕ} (x : ℝ) :
    ∏ i : Fin n, ∏ j : Fin n, (if i.val < j.val then x else 1) = x ^ (n * (n - 1) / 2) := by
  have hrow : ∀ i : Fin n, ∏ j : Fin n, (if i.val < j.val then x else 1) = x ^ (n - 1 - i.val) := by
    intro i
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    have h1 := Fin.card_filter_val_lt (n := n) (m := i.val + 1)
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun j : Fin n => i.val < j.val)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have h3 : (Finset.univ.filter fun j : Fin n => ¬ i.val < j.val) =
        Finset.univ.filter fun j : Fin n => j.val < i.val + 1 := by
      ext j; simp
    rw [h3, h1] at h2
    have := i.isLt
    omega
  rw [Finset.prod_congr rfl fun i _ => hrow i, Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, Finset.sum_range_reflect (fun i => i) n,
    Finset.sum_range_id]

/-- `Δ(L t) = L^(n(n-1)/2) Δ(t)`. -/
theorem vandermonde_smul {n : ℕ} (L : ℝ) (t : Fin n → ℝ) :
    vandermonde (L • t) = L ^ (n * (n - 1) / 2) * vandermonde t := by
  unfold vandermonde
  rw [← prod_ite_lt_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp [Pi.smul_apply, smul_eq_mul, mul_sub]

/-- `2 · (n(n-1)/2) = n(n-1)`. -/
theorem two_mul_pairs (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rw [← Finset.sum_range_id, mul_comm, Finset.sum_range_id_mul_two]

/-! ### The Laguerre integrand and its approximations -/

/-- The integrand of 5.14.5. -/
@[expose]
def lagIntegrand (n m : ℕ) (hm : m ≤ n) (a c : ℂ) (x : Fin n → ℝ) : ℂ :=
  (∏ i : Fin m, (x (Fin.castLE hm i) : ℂ)) *
    (∏ i : Fin n, (x i : ℂ) ^ (a - 1) * Complex.exp (-(x i : ℂ))) *
    ((|vandermonde x| : ℝ) : ℂ) ^ (2 * c)

/-- Its approximation with `(1 - x/N)^N` in place of `e^{-x}`. -/
@[expose]
def lagApprox (n m : ℕ) (hm : m ≤ n) (a c : ℂ) (N : ℕ) (x : Fin n → ℝ) : ℂ :=
  (∏ i : Fin m, (x (Fin.castLE hm i) : ℂ)) *
    (∏ i : Fin n, (x i : ℂ) ^ (a - 1) * (((1 - x i / N) ^ N : ℝ) : ℂ)) *
    ((|vandermonde x| : ℝ) : ℂ) ^ (2 * c)

/-- `∏_{i<j} |tᵢ - tⱼ|^(2c) = |Δ(t)|^(2c)`. -/
theorem prod_ite_abs_cpow_eq {n : ℕ} (c : ℂ) (t : Fin n → ℝ) :
    (∏ i : Fin n, ∏ j : Fin n,
      if i.val < j.val then ((|t i - t j| : ℝ) : ℂ) ^ (2 * c) else 1) =
      ((|vandermonde t| : ℝ) : ℂ) ^ (2 * c) := by
  unfold vandermonde
  rw [Finset.abs_prod]
  simp_rw [Finset.abs_prod]
  rw [TauCeti.ofReal_prod_cpow _ (fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [TauCeti.ofReal_prod_cpow _ (fun j _ => abs_nonneg _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- After scaling by `N`, the Laguerre approximant is a power of `N` times Aomoto's integrand with
`b = N + 1`. -/
theorem lagApprox_smul {n m : ℕ} (hm : m ≤ n) (a c : ℂ) {N : ℕ} (hN : 0 < N)
    {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) :
    lagApprox n m hm a c N ((N : ℝ) • t) =
      (N : ℂ) ^ ((m : ℂ) + n * (a - 1) + ((n * (n - 1) : ℕ) : ℂ) * c) *
        (DLMF.Selberg.selbergIntegrand n a ((N : ℂ) + 1) c t *
          ∏ i : Fin m, (t (Fin.castLE hm i) : ℂ)) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold lagApprox DLMF.Selberg.selbergIntegrand
  rw [prod_ite_abs_cpow_eq, vandermonde_smul, abs_mul, abs_pow, abs_of_pos hNpos,
    Complex.ofReal_mul (_ ^ _), Complex.mul_cpow_ofReal_nonneg (by positivity) (abs_nonneg _),
    ofReal_pow_cpow hNpos]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  have h1 : ∏ i : Fin m, ((N : ℂ) * (t (Fin.castLE hm i) : ℂ)) =
      (N : ℂ) ^ m * ∏ i : Fin m, (t (Fin.castLE hm i) : ℂ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : ∏ i : Fin n, ((N : ℂ) * (t i : ℂ)) ^ (a - 1) * (((1 - N * t i / N) ^ N : ℝ) : ℂ) =
      ((N : ℂ) ^ (a - 1)) ^ n *
        ∏ i : Fin n, (t i : ℂ) ^ (a - 1) * (1 - (t i : ℂ)) ^ ((N : ℂ) + 1 - 1) := by
    rw [show ((N : ℂ) ^ (a - 1)) ^ n = ∏ _i : Fin n, (N : ℂ) ^ (a - 1) by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hmul : ((N : ℂ) * (t i : ℂ)) ^ (a - 1) = (N : ℂ) ^ (a - 1) * (t i : ℂ) ^ (a - 1) := by
      have := Complex.mul_cpow_ofReal_nonneg hNpos.le (ht i) (a - 1)
      simpa using this
    rw [hmul, mul_div_cancel_left₀ _ hN0, add_sub_cancel_right, Complex.cpow_natCast]
    push_cast
    ring
  rw [h1, h2]
  have hexp : (N : ℂ) ^ m * ((N : ℂ) ^ (a - 1)) ^ n *
      (N : ℂ) ^ (((n * (n - 1) / 2 : ℕ) : ℂ) * (2 * c)) =
      (N : ℂ) ^ ((m : ℂ) + n * (a - 1) + ((n * (n - 1) : ℕ) : ℂ) * c) := by
    rw [Complex.cpow_add _ _ hNC, Complex.cpow_add _ _ hNC, ← Complex.cpow_nat_mul,
      Complex.cpow_natCast]
    congr 2
    rw [show ((n * (n - 1) : ℕ) : ℂ) = 2 * ((n * (n - 1) / 2 : ℕ) : ℂ) by
      have := two_mul_pairs n
      exact_mod_cast this.symm]
    ring
  rw [← hexp]
  ring

/-- Evaluation of the integral of the Laguerre approximant over `(0, N]ⁿ` by Aomoto's integral. -/
theorem integral_lagApprox_eq {n m : ℕ} (hm : m ≤ n) {a c : ℂ} (ha : 0 < a.re) (hc : 0 < c.re)
    {N : ℕ} (hN : 0 < N) :
    ∫ x in Set.pi Set.univ (fun _ => Ioc (0 : ℝ) N), lagApprox n m hm a c N x =
      (N : ℂ) ^ n * (N : ℂ) ^ ((m : ℂ) + n * (a - 1) + ((n * (n - 1) : ℕ) : ℂ) * c) *
        ((∏ j : Fin m, (a + (n - 1 - j : ℕ) * c) / (a + ((N : ℂ) + 1) + (2 * n - 2 - j : ℕ) * c)) *
          ∏ j : Fin n, Gamma (a + (j : ℕ) * c) * Gamma (((N : ℂ) + 1) + (j : ℕ) * c) *
            Gamma (1 + ((j : ℕ) + 1) * c) /
            (Gamma (a + ((N : ℂ) + 1) + (n + j - 1 : ℕ) * c) * Gamma (1 + c))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : 0 < ((N : ℂ) + 1).re := by simp; positivity
  rw [integral_pi_Ioc_scale _ hNpos, mul_assoc,
    ← DLMF.Selberg.aomoto_integral hm ha hb hc, Complex.ofReal_natCast]
  congr 1
  have hae : (Set.pi Set.univ fun _ => Ioc (0 : ℝ) 1 : Set (Fin n → ℝ)) =ᵐ[volume]
      (Set.pi Set.univ fun _ => Icc (0 : ℝ) 1) := by
    rw [volume_pi]
    have := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := fun _ => (0 : ℝ)) (g := fun _ => (1 : ℝ))
    rwa [← Set.pi_univ_Icc] at this
  rw [← setIntegral_congr_set hae, ← integral_const_mul]
  · refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun t ht => ?_
    exact lagApprox_smul hm a c hN fun i => (ht i (Set.mem_univ _)).1.le
/-! ### Domination -/

/-- `|Δ(x)| ≤ (∏ (1 + xᵢ))^(2n)` for `xᵢ ≥ 0`. -/
theorem abs_vandermonde_le {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    |vandermonde x| ≤ (∏ i, (1 + x i)) ^ (2 * n) := by
  unfold vandermonde
  rw [Finset.abs_prod]
  have hstep : ∀ i j : Fin n, |if i.val < j.val then x i - x j else 1| ≤ (1 + x i) * (1 + x j) := by
    intro i j
    have hi := hx i
    have hj := hx j
    split_ifs
    · rw [abs_le]; constructor <;> nlinarith
    · simp; nlinarith
  calc ∏ i, |∏ j, if i.val < j.val then x i - x j else 1|
      = ∏ i, ∏ j, |if i.val < j.val then x i - x j else 1| := by simp_rw [Finset.abs_prod]
    _ ≤ ∏ i : Fin n, ∏ j : Fin n, ((1 + x i) * (1 + x j)) := by
        refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun j _ => abs_nonneg _)
          fun i _ => Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hstep i j
    _ = (∏ i, (1 + x i)) ^ (2 * n) := by
        simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_pow, two_mul, pow_add]

/-- `∏_{i<m} x_i ≤ ∏ (1 + xᵢ)` for `xᵢ ≥ 0`. -/
theorem prod_castLE_le {n m : ℕ} (hm : m ≤ n) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∏ i : Fin m, x (Fin.castLE hm i) ≤ ∏ i, (1 + x i) := by
  calc ∏ i : Fin m, x (Fin.castLE hm i) ≤ ∏ i : Fin m, (1 + x (Fin.castLE hm i)) :=
        Finset.prod_le_prod₀ (fun i _ => hx _) fun i _ => by linarith [hx (Fin.castLE hm i)]
    _ = ∏ i ∈ Finset.univ.map (Fin.castLEEmb hm), (1 + x i) := by rw [Finset.prod_map]; rfl
    _ ≤ ∏ i, (1 + x i) :=
        Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
          (fun i _ => by linarith [hx i]) fun i _ _ => by linarith [hx i]

/-- The one-variable majorant `y^{α-1} e^{-y} (1+y)^M`. -/
@[expose]
def lagMajor (α M : ℝ) (y : ℝ) : ℝ := y ^ (α - 1) * Real.exp (-y) * (1 + y) ^ M

/-- `y^(α-1) e^(-y) (1 + y)^M` is integrable on `(0, ∞)` for `α > 0`, `M ≥ 0`. -/
theorem integrableOn_lagMajor {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M) :
    IntegrableOn (lagMajor α M) (Ioi 0) := by
  have h1 := Real.GammaIntegral_convergent hα
  have h2 := Real.GammaIntegral_convergent (show 0 < α + M by linarith)
  refine ((h1.add h2).const_mul (2 ^ M)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    unfold lagMajor
    refine ContinuousOn.mul (ContinuousOn.mul ?_ (by fun_prop)) ?_
    · exact ContinuousOn.rpow_const continuousOn_id fun y hy => Or.inl (ne_of_gt hy)
    · exact ContinuousOn.rpow_const (by fun_prop) fun y hy =>
        Or.inl (by have : (0 : ℝ) < y := hy; positivity)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun y (hy : 0 < y) => ?_
    unfold lagMajor
    have hb : (1 + y) ^ M ≤ 2 ^ M * (1 + y ^ M) := by
      rcases le_total y 1 with hy1 | hy1
      · calc (1 + y) ^ M ≤ 2 ^ M := Real.rpow_le_rpow (by positivity) (by linarith) hM
          _ ≤ 2 ^ M * (1 + y ^ M) := le_mul_of_one_le_right (by positivity)
              (by linarith [Real.rpow_nonneg hy.le M])
      · calc (1 + y) ^ M ≤ (2 * y) ^ M := Real.rpow_le_rpow (by positivity) (by linarith) hM
          _ = 2 ^ M * y ^ M := Real.mul_rpow (by norm_num) hy.le
          _ ≤ 2 ^ M * (1 + y ^ M) := by gcongr; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc y ^ (α - 1) * Real.exp (-y) * (1 + y) ^ M
        ≤ y ^ (α - 1) * Real.exp (-y) * (2 ^ M * (1 + y ^ M)) := by gcongr
      _ = 2 ^ M * (Real.exp (-y) * y ^ (α - 1) + Real.exp (-y) * y ^ (α + M - 1)) := by
          rw [show α + M - 1 = (α - 1) + M by ring, Real.rpow_add hy]
          ring

/-- The product majorant `∏ y_i^(α-1) e^(-yᵢ) (1 + yᵢ)^M` is integrable on `(0, ∞)ⁿ`. -/
theorem integrableOn_prod_lagMajor {n : ℕ} {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M) :
    IntegrableOn (fun x : Fin n → ℝ => ∏ i, lagMajor α M (x i))
      (Set.pi Set.univ fun _ => Ioi (0 : ℝ)) := by
  rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (fun _ => integrableOn_lagMajor hα hM)

/-- Domination of the Laguerre approximant on `(0, N]ⁿ` by the product majorant. -/
theorem norm_lagApprox_le {n m : ℕ} (hm : m ≤ n) {a c : ℂ} (hc : 0 < c.re) {N : ℕ}
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Ioc (0 : ℝ) N) :
    ‖lagApprox n m hm a c N x‖ ≤ ∏ i, lagMajor a.re (1 + 4 * n * c.re) (x i) := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).1.le
  set P := ∏ i, (1 + x i) with hP
  have hP1 : 1 ≤ P := Finset.one_le_prod₀ fun i _ => by linarith [hx0 i]
  have hP0 : 0 < P := by linarith
  unfold lagApprox
  rw [norm_mul, norm_mul, norm_prod, norm_prod,
    Complex.norm_cpow_eq_rpow_re_of_nonneg (abs_nonneg _) (by simp; linarith)]
  have h1 : ∏ i : Fin m, ‖(x (Fin.castLE hm i) : ℂ)‖ ≤ P := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx0 _)]
    exact prod_castLE_le hm hx0
  have h2 : ∏ i : Fin n, ‖(x i : ℂ) ^ (a - 1) * (((1 - x i / N) ^ N : ℝ) : ℂ)‖ ≤
      ∏ i : Fin n, (x i ^ (a.re - 1) * Real.exp (-x i)) := by
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    have hxN : x i ≤ N := (hx i).2
    have hN : (0 : ℝ) < N := lt_of_lt_of_le (hx i).1 hxN
    have hq : 0 ≤ 1 - x i / N := by rw [sub_nonneg, div_le_one hN]; exact hxN
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hx i).1, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq N)]
    simp only [Complex.sub_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left (Real.one_sub_div_pow_le_exp_neg hxN)
      (Real.rpow_nonneg (hx0 i) _)
  have h3 : |vandermonde x| ^ (2 * c).re ≤ P ^ (4 * n * c.re) := by
    have hre : (2 * c).re = 2 * c.re := by simp
    rw [hre]
    calc |vandermonde x| ^ (2 * c.re) ≤ (P ^ (2 * n)) ^ (2 * c.re) :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_vandermonde_le hx0) (by linarith)
      _ = P ^ (4 * n * c.re) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]; push_cast; ring_nf
  calc (∏ i : Fin m, ‖(x (Fin.castLE hm i) : ℂ)‖) *
        (∏ i : Fin n, ‖(x i : ℂ) ^ (a - 1) * (((1 - x i / N) ^ N : ℝ) : ℂ)‖) *
        |vandermonde x| ^ (2 * c).re
      ≤ P * (∏ i : Fin n, (x i ^ (a.re - 1) * Real.exp (-x i))) * P ^ (4 * n * c.re) := by
        gcongr
        exact mul_nonneg hP0.le (Finset.prod_nonneg fun i _ =>
          mul_nonneg (Real.rpow_nonneg (hx0 i) _) (Real.exp_pos _).le)
    _ = (∏ i : Fin n, (x i ^ (a.re - 1) * Real.exp (-x i))) * P ^ (1 + 4 * n * c.re) := by
        rw [Real.rpow_add hP0, Real.rpow_one]; ring
    _ = ∏ i, lagMajor a.re (1 + 4 * n * c.re) (x i) := by
        rw [hP, ← Real.finsetProd_rpow _ _ fun i _ => by linarith [hx0 i],
          ← Finset.prod_mul_distrib]
        rfl

/-- The Laguerre approximant is measurable. -/
theorem measurable_lagApprox (n m : ℕ) (hm : m ≤ n) (a c : ℂ) (N : ℕ) :
    Measurable (lagApprox n m hm a c N) := by
  unfold lagApprox vandermonde
  fun_prop

/-- The Laguerre approximants converge pointwise to the integrand of 5.14.5. -/
theorem tendsto_lagApprox {n m : ℕ} (hm : m ≤ n) (a c : ℂ) (x : Fin n → ℝ) :
    Tendsto (fun N : ℕ => lagApprox n m hm a c N x) atTop (𝓝 (lagIntegrand n m hm a c x)) := by
  unfold lagApprox lagIntegrand
  refine (tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => ?_)).mul tendsto_const_nhds
  refine tendsto_const_nhds.mul ?_
  have h := Real.tendsto_one_add_div_pow_exp (-x i)
  have h2 := (Complex.continuous_ofReal.tendsto _).comp h
  rw [Complex.ofReal_exp, Complex.ofReal_neg] at h2
  refine h2.congr fun N => ?_
  simp [neg_div, sub_eq_add_neg]

/-- The integrals of the Laguerre approximants converge to the integral of 5.14.5 (dominated
convergence). -/
theorem tendsto_integral_lagApprox {n m : ℕ} (hm : m ≤ n) {a c : ℂ} (ha : 0 < a.re)
    (hc : 0 < c.re) :
    Tendsto (fun N : ℕ => ∫ x in Set.pi Set.univ (fun _ => Ioc (0 : ℝ) N),
        lagApprox n m hm a c N x) atTop
      (𝓝 (∫ x in Set.pi Set.univ (fun _ => Ioi (0 : ℝ)), lagIntegrand n m hm a c x)) := by
  have hsub : ∀ N : ℕ, (Set.pi Set.univ (fun _ => Ioc (0 : ℝ) N) : Set (Fin n → ℝ)) ⊆
      Set.pi Set.univ (fun _ => Ioi (0 : ℝ)) :=
    fun N x hx i hi => (hx i hi).1
  have hrw : ∀ N : ℕ, ∫ x in Set.pi Set.univ (fun _ => Ioc (0 : ℝ) N), lagApprox n m hm a c N x =
      ∫ x in Set.pi Set.univ (fun _ => Ioi (0 : ℝ)),
        (Set.pi Set.univ (fun _ => Ioc (0 : ℝ) N)).indicator (lagApprox n m hm a c N) x := by
    intro N
    rw [setIntegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioc),
      Set.inter_eq_right.mpr (hsub N)]
  simp_rw [hrw]
  have hM : (0 : ℝ) ≤ 1 + 4 * n * c.re := by positivity
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ∏ i, lagMajor a.re (1 + 4 * n * c.re) (x i))
    (Eventually.of_forall fun N => ((measurable_lagApprox n m hm a c N).indicator
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)).aestronglyMeasurable)
    (Eventually.of_forall fun N => ?_) (integrableOn_prod_lagMajor ha hM) ?_
  · rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)]
    refine Eventually.of_forall fun x hx => ?_
    by_cases hxN : x ∈ Set.pi Set.univ (fun _ => Ioc (0 : ℝ) N)
    · rw [Set.indicator_of_mem hxN]
      exact norm_lagApprox_le hm hc fun i => hxN i (Set.mem_univ _)
    · rw [Set.indicator_of_notMem hxN, norm_zero]
      refine Finset.prod_nonneg fun i _ => ?_
      have := hx i (Set.mem_univ _)
      unfold lagMajor
      have : (0 : ℝ) < x i := this
      positivity
  · rw [ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)]
    refine Eventually.of_forall fun x hx => ?_
    have hev : ∀ᶠ N : ℕ in atTop, x ∈ Set.pi Set.univ (fun _ => Ioc (0 : ℝ) N) := by
      have : ∀ i, ∀ᶠ N : ℕ in atTop, x i ≤ N := fun i =>
        tendsto_natCast_atTop_atTop.eventually_ge_atTop (x i)
      filter_upwards [Filter.eventually_all.2 this] with N hN i _
      exact ⟨hx i (Set.mem_univ _), hN i⟩
    refine (tendsto_lagApprox hm a c x).congr' ?_
    filter_upwards [hev] with N hN
    rw [Set.indicator_of_mem hN]

/-! ### The limit of the right-hand side -/

/-- `N/(N + β) → 1`. -/
theorem tendsto_natCast_div_add (β : ℂ) :
    Tendsto (fun N : ℕ => (N : ℂ) / (N + β)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun N : ℕ => β / (N : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_div, Complex.norm_natCast]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun N : ℕ => ((N + β) / (N : ℂ))⁻¹) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℂ))).add h0
    rw [add_zero] at this
    have h2 := this.inv₀ one_ne_zero
    rw [inv_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    rw [add_div, div_self this]
  refine h1.congr fun N => ?_
  rw [inv_div]

/-- `Γ(N + p)/Γ(N + q) · N^(q-p) → 1`. -/
theorem tendsto_Gamma_ratio_nat (p q : ℂ) :
    Tendsto (fun N : ℕ => Gamma (N + p) / Gamma (N + q) * (N : ℂ) ^ (q - p)) atTop (𝓝 1) := by
  have h := (Gamma_ratio_power (a := p) (b := q)).comp tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  simp only [Function.comp_apply, Complex.ofReal_natCast]
  rw [div_eq_mul_inv _ ((N : ℂ) ^ (p - q)), ← Complex.cpow_neg, neg_sub]

/-- The evaluated right-hand sides of the Laguerre approximation converge to the right-hand side of
5.14.5. -/
theorem tendsto_lag_rhs {n m : ℕ} (hn : 0 < n) {a c : ℂ} :
    Tendsto (fun N : ℕ =>
      (N : ℂ) ^ n * (N : ℂ) ^ ((m : ℂ) + n * (a - 1) + ((n * (n - 1) : ℕ) : ℂ) * c) *
        ((∏ j : Fin m, (a + (n - 1 - j : ℕ) * c) / (a + ((N : ℂ) + 1) + (2 * n - 2 - j : ℕ) * c)) *
          ∏ j : Fin n, Gamma (a + (j : ℕ) * c) * Gamma (((N : ℂ) + 1) + (j : ℕ) * c) *
            Gamma (1 + ((j : ℕ) + 1) * c) /
            (Gamma (a + ((N : ℂ) + 1) + (n + j - 1 : ℕ) * c) * Gamma (1 + c)))) atTop
      (𝓝 ((∏ j : Fin m, (a + (n - 1 - j : ℕ) * c)) *
        ∏ j : Fin n, (Gamma (a + (j : ℕ) * c) * Gamma (1 + ((j : ℕ) + 1) * c) /
          Gamma (1 + c)))) := by
  set w : ℂ := a + ((n - 1 : ℕ) : ℂ) * c with hw
  have hlim : Tendsto (fun N : ℕ =>
      (∏ j : Fin m, (a + (n - 1 - j : ℕ) * c) *
        ((N : ℂ) / (N + (a + 1 + (2 * n - 2 - j : ℕ) * c)))) *
      ∏ j : Fin n, (Gamma (a + (j : ℕ) * c) * Gamma (1 + ((j : ℕ) + 1) * c) / Gamma (1 + c) *
        (Gamma (N + (1 + (j : ℕ) * c)) / Gamma (N + (a + 1 + (n + j - 1 : ℕ) * c)) *
          (N : ℂ) ^ ((a + 1 + (n + j - 1 : ℕ) * c) - (1 + (j : ℕ) * c))))) atTop
      (𝓝 ((∏ j : Fin m, (a + (n - 1 - j : ℕ) * c)) *
        ∏ j : Fin n, (Gamma (a + (j : ℕ) * c) * Gamma (1 + ((j : ℕ) + 1) * c) /
          Gamma (1 + c)))) := by
    refine Tendsto.mul ?_ ?_
    · have := tendsto_finsetProd (Finset.univ : Finset (Fin m)) fun j _ =>
        (tendsto_const_nhds (x := a + ((n - 1 - j : ℕ) : ℂ) * c)).mul
          (tendsto_natCast_div_add (a + 1 + ((2 * n - 2 - j : ℕ) : ℂ) * c))
      simpa using this
    · have := tendsto_finsetProd (Finset.univ : Finset (Fin n)) fun j _ =>
        (tendsto_const_nhds (x := Gamma (a + ((j : ℕ) : ℂ) * c) *
          Gamma (1 + (((j : ℕ) : ℂ) + 1) * c) / Gamma (1 + c))).mul
          (tendsto_Gamma_ratio_nat (1 + ((j : ℕ) : ℂ) * c)
            (a + 1 + ((n + j - 1 : ℕ) : ℂ) * c))
      simpa using this
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hexp : ∀ j : Fin n, (a + 1 + ((n + j - 1 : ℕ) : ℂ) * c) - (1 + ((j : ℕ) : ℂ) * c) = w := by
    intro j
    rw [hw, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  simp_rw [hexp]
  -- regroup the powers of `N`
  have hpow : (N : ℂ) ^ n * (N : ℂ) ^ ((m : ℂ) + n * (a - 1) + ((n * (n - 1) : ℕ) : ℂ) * c) =
      (∏ _j : Fin m, (N : ℂ)) * ∏ _j : Fin n, (N : ℂ) ^ w := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_univ, Fintype.card_fin, ← Complex.cpow_nat_mul, ← Complex.cpow_natCast,
      ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hN', ← Complex.cpow_add _ _ hN']
    congr 1
    rw [hw, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast; ring
  rw [hpow]
  rw [show ∀ (A B C D : ℂ), A * B * (C * D) = (A * C) * (B * D) from fun A B C D => by ring,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    field_simp
    ring_nf
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [show ((N : ℂ) + 1) + ((j : ℕ) : ℂ) * c = N + (1 + ((j : ℕ) : ℂ) * c) by ring,
      show a + ((N : ℂ) + 1) + ((n + j - 1 : ℕ) : ℂ) * c =
        N + (a + 1 + ((n + j - 1 : ℕ) : ℂ) * c) by ring]
    ring

/-- Laguerre form of the Selberg integral, DLMF 5.14.5: the integral over `(0, ∞)ⁿ` of
`t₁ ⋯ tₘ ∏ tᵢ^(a-1) e^(-tᵢ) |Δ(t)|^(2c)` is an explicit product of Gamma values. -/
@[dlmf 5.14.E5]
theorem selberg_laguerrePolynomialL {n m : ℕ} {a c : ℂ} (hm : m ≤ n)
    (ha : 0 < a.re) (hc : 0 < c.re) :
    ∫ t : Fin n → ℝ in Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ),
        (∏ i : Fin m, (t (Fin.castLE hm i) : ℂ)) *
          (∏ i : Fin n, (t i : ℂ) ^ (a - 1) * Complex.exp (-(t i : ℂ))) *
          ((|vandermonde t| : ℝ) : ℂ) ^ (2 * c) =
      (∏ k : Fin m, (a + (n - 1 - k : ℕ) * c)) *
        (∏ k : Fin n, Complex.Gamma (a + (n - 1 - k : ℕ) * c) *
          Complex.Gamma (1 + ((k : ℕ) + 1) * c)) /
        Complex.Gamma (1 + c) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : m = 0 := Nat.le_zero.mp hm
    have hset : (Set.pi Set.univ fun _ => Set.Ioi (0 : ℝ) : Set (Fin 0 → ℝ)) = Set.univ :=
      Set.eq_univ_of_forall fun t => fun i => i.elim0
    rw [hset, Measure.restrict_univ]
    simp [vandermonde, Measure.real, volume_pi]
  have hlim := tendsto_integral_lagApprox hm ha hc
  have hrhs := tendsto_lag_rhs (m := m) (a := a) (c := c) hn
  have hrhs' := hrhs.congr' (by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (integral_lagApprox_eq hm ha hc hN).symm)
  have hJ := tendsto_nhds_unique hlim hrhs'
  change ∫ t in _, lagIntegrand n m hm a c t = _
  rw [hJ]
  have hrefl : ∏ k : Fin n, Complex.Gamma (a + (n - 1 - k : ℕ) * c) =
      ∏ k : Fin n, Complex.Gamma (a + (k : ℕ) * c) := by
    rw [Fin.prod_univ_eq_prod_range (fun k => Complex.Gamma (a + (n - 1 - k : ℕ) * c)) n,
      Fin.prod_univ_eq_prod_range (fun k => Complex.Gamma (a + (k : ℕ) * c)) n]
    exact Finset.prod_range_reflect (fun k => Complex.Gamma (a + (k : ℕ) * c)) n
  rw [Finset.prod_mul_distrib, hrefl, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end LaguerreLimit

end DLMF.Gamma

end

end
