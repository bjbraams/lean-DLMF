/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Mathieu.Basic.Spectral
import DLMF.Mathieu.EigenvalueInterlacing
import DLMF.Mathieu.SmallQFourierCoefficients
import DLMF.Mathieu.SmallQSpectrum
import DLMF.Mathieu.Properties.Spectra

/-!
# The leading term of `a_m(q) - b_m(q)`

For `m ≥ 1`, `a_m(q) - b_m(q) = 2q^m/(2^{m-1}(m-1)!)² (1 + O(q²))` as `q → 0` (DLMF 28.6.15).
The proof refines the descent of `DLMF.Mathieu.EigenvalueInterlacing` through the exact rows of
the Fourier recurrences of `ce_m` and `se_m` to a relative error `O(q²)` and inserts the lowest
coefficients into the Green identity `(a_m - b_m) ∑ A_j B_j = 2q A_* B_*`.

## Main results

* `isBigO_mathieuA_sub_mathieuB_sub`, `exists_mathieuA_sub_mathieuB_eq`:
  `a_m(q) - b_m(q) = 2q^m/(2^{m-1}(m-1)!)² (1 + O(q²))` (DLMF 28.6.15).
-/

public noncomputable section

open Complex Set Filter Asymptotics
open scoped Topology Real

namespace DLMF.Mathieu

/-! ### The leading term of `a_m(q) - b_m(q)`

Through the rows of the recurrences whose diagonal is exactly `(2i+δ)²` the descent of 28.4.23
gains a factor `q²` per step once `a - m² = O(q²)` is known; this gives the lowest coefficients
with relative error `O(q²)` and, through the Green identity, 28.6.15. -/

namespace SmallQFourier

/-- One step of the refined induction: with `‖E - D‖ ≤ K q²` the error gains a factor `q²`. -/
private lemma step_bound_sq {q : ℝ} {D E X Y L An c : ℂ} {C K : ℝ} {k : ℕ}
    (hrow : D * X = q * (L + Y)) (hD : 1 ≤ ‖D‖)
    (hY : ‖Y - c * (q : ℂ) ^ k * An‖ ≤ C * (|q| ^ (k + 2) * ‖An‖))
    (hL : ‖L‖ ≤ 2 * ((3 * |q|) ^ (k + 2) * ‖An‖)) (hED : ‖E - D‖ ≤ K * q ^ 2) (hE : E ≠ 0) :
    ‖X - c / E * (q : ℂ) ^ (k + 1) * An‖ ≤
      (C + 2 * 3 ^ (k + 2) + K * ‖c‖ / ‖E‖) * (|q| ^ (k + 3) * ‖An‖) := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD; linarith
  have key : X - c / E * (q : ℂ) ^ (k + 1) * An =
      ((q : ℂ) * (Y - c * (q : ℂ) ^ k * An) + q * L +
        c * (q : ℂ) ^ (k + 1) * An * ((E - D) / E)) / D := by
    rw [eq_div_iff hD0]
    have hc : c * E * E⁻¹ = c := by field_simp
    linear_combination hrow - ((q : ℂ) * (q : ℂ) ^ k * An) * hc
  have hqn : ‖(q : ℂ)‖ = |q| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hA := norm_nonneg An
  have hq0 := abs_nonneg q
  have t1 : ‖(q : ℂ) * (Y - c * (q : ℂ) ^ k * An)‖ ≤ C * (|q| ^ (k + 3) * ‖An‖) := by
    rw [norm_mul, hqn]
    calc |q| * ‖Y - c * (q : ℂ) ^ k * An‖ ≤ |q| * (C * (|q| ^ (k + 2) * ‖An‖)) := by gcongr
      _ = _ := by ring
  have t2 : ‖(q : ℂ) * L‖ ≤ 2 * 3 ^ (k + 2) * (|q| ^ (k + 3) * ‖An‖) := by
    rw [norm_mul, hqn]
    calc |q| * ‖L‖ ≤ |q| * (2 * ((3 * |q|) ^ (k + 2) * ‖An‖)) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have t3 : ‖c * (q : ℂ) ^ (k + 1) * An * ((E - D) / E)‖ ≤
      K * ‖c‖ / ‖E‖ * (|q| ^ (k + 3) * ‖An‖) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, hqn, norm_div]
    have hE' : 0 < ‖E‖ := norm_pos_iff.2 hE
    calc ‖c‖ * |q| ^ (k + 1) * ‖An‖ * (‖E - D‖ / ‖E‖)
        ≤ ‖c‖ * |q| ^ (k + 1) * ‖An‖ * (K * q ^ 2 / ‖E‖) := by gcongr
      _ = _ := by rw [← sq_abs q]; field_simp; ring
  rw [key, norm_div]
  calc _ ≤ ‖(q : ℂ) * (Y - c * (q : ℂ) ^ k * An) + q * L +
        c * (q : ℂ) ^ (k + 1) * An * ((E - D) / E)‖ :=
        div_le_self (norm_nonneg _) hD
    _ ≤ _ := norm_add₃_le.trans (by linarith)

/-- The eigenvalue is `m² + O(q²)` when row `n` has the exact diagonal entry `m²`. -/
private lemma eventually_norm_sub_sq_le_nine_mul_sq {δ n m : ℕ} {β : ℂ} {d : ℝ → ℕ → ℂ}
    {a : ℝ → ℂ} {A : ℝ → ℕ → ℂ} (hm : m = 2 * n + δ) (hβ : ‖β‖ ≤ 2)
    (hrec : ∀ q : ℝ, SolvesRecurrence (d q) β q (a q) (A q))
    (hlim : ∀ q, Tendsto (A q) atTop (𝓝 0))
    (hd : ∀ q i, ‖d q i - (((2 * i + δ : ℕ) : ℂ)) ^ 2‖ ≤ |q|)
    (ha : ∀ᶠ q in 𝓝 0, ‖a q - (m : ℂ) ^ 2‖ ≤ 4 * |q|) (hdn : ∀ q, d q n = (m : ℂ) ^ 2)
    (hne : ∀ q, ∃ i, A q i ≠ 0) :
    ∀ᶠ q : ℝ in 𝓝 0, ‖a q - (m : ℂ) ^ 2‖ ≤ 9 * q ^ 2 := by
  filter_upwards [eventually_one_le_norm_sub_diagonal hm hd ha] with q hall
  obtain ⟨h8, -, hgap⟩ := hall
  have hq4 : ‖(q : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hqn : ‖(q : ℂ)‖ = |q| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hdec := norm_le_pow_dist_mul_of_solvesRecurrence hβ (hrec q) (hlim q) hq4 hgap
  rw [hqn] at hdec
  have hAn : A q n ≠ 0 := ne_zero_of_decay hdec (hne q)
  have hrow : (a q - (m : ℂ) ^ 2) * A q n =
      q * (recurrenceLower β (A q) n + A q (n + 1)) := by
    have := hrec q n
    simp only [recurrenceOperator, hdn] at this
    linear_combination -this
  have hL : ‖recurrenceLower β (A q) n‖ ≤ 2 * (3 * |q| * ‖A q n‖) :=
    norm_recurrenceLower_le hβ (A q) (by positivity) fun j hj => by
      have := hdec j
      rwa [show Nat.dist j n = 1 by simp [Nat.dist]; omega, pow_one] at this
  have hU : ‖A q (n + 1)‖ ≤ 3 * |q| * ‖A q n‖ := by
    have := hdec (n + 1)
    rwa [show Nat.dist (n + 1) n = 1 by simp [Nat.dist], pow_one] at this
  have hpos := norm_pos_iff.2 hAn
  have key : ‖a q - (m : ℂ) ^ 2‖ * ‖A q n‖ ≤ 9 * q ^ 2 * ‖A q n‖ := by
    rw [← norm_mul, hrow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |q| * ‖recurrenceLower β (A q) n + A q (n + 1)‖
        ≤ |q| * (2 * (3 * |q| * ‖A q n‖) + 3 * |q| * ‖A q n‖) := by
          gcongr; exact (norm_add_le _ _).trans (add_le_add hL hU)
      _ = 9 * q ^ 2 * ‖A q n‖ := by rw [← sq_abs q]; ring
  exact le_of_mul_le_mul_right key hpos

/-- **Refined downward estimate**: if the rows `n - s, …, n - 1` have exact diagonal entries
and `a = m² + O(q²)`, then `A_{n-k} = c_k q^k A_n + O(q^{k+2} A_n)`. -/
private lemma down_isBigO_sq {δ n m s : ℕ} {β : ℂ} {d : ℝ → ℕ → ℂ} {a : ℝ → ℂ}
    {A : ℝ → ℕ → ℂ} (hm : m = 2 * n + δ) (hβ : ‖β‖ ≤ 2)
    (hrec : ∀ q : ℝ, SolvesRecurrence (d q) β q (a q) (A q))
    (hlim : ∀ q, Tendsto (A q) atTop (𝓝 0))
    (hd : ∀ q i, ‖d q i - (((2 * i + δ : ℕ) : ℂ)) ^ 2‖ ≤ |q|)
    (ha : ∀ᶠ q in 𝓝 0, ‖a q - (m : ℂ) ^ 2‖ ≤ 4 * |q|)
    (ha2 : ∀ᶠ q in 𝓝 0, ‖a q - (m : ℂ) ^ 2‖ ≤ 9 * q ^ 2)
    (hdiag : ∀ q i, n - s ≤ i → i < n → d q i = (((2 * i + δ : ℕ) : ℂ)) ^ 2) (hs : s ≤ n) :
    ∀ k ≤ s, (fun q : ℝ => A q (n - k) - descendingCoefficient m k * (q : ℂ) ^ k * A q n)
      =O[𝓝 0] (fun q : ℝ => q ^ (k + 2) * ‖A q n‖) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero, descendingCoefficient_zero, pow_zero, one_mul, sub_self]
    exact isBigO_zero _ _
  | succ k ih =>
    intro hk
    obtain ⟨C, hC⟩ := (ih (by omega)).bound
    set i := n - (k + 1) with hi
    set E : ℂ := (m : ℂ) ^ 2 - (((2 * i + δ : ℕ) : ℂ)) ^ 2 with hEdef
    have hE : E ≠ 0 := (sq_sub_sq_descending hm (by omega)).2
    refine IsBigO.of_bound (C + 2 * 3 ^ (k + 2) + 9 * ‖descendingCoefficient m k‖ / ‖E‖) ?_
    filter_upwards [hC, eventually_one_le_norm_sub_diagonal hm hd ha, ha2]
      with q hq hall ha2q
    obtain ⟨h8, ham, hgap⟩ := hall
    have hpn : ∀ (j : ℕ) (x : ℂ), ‖q ^ j * ‖x‖‖ = |q| ^ j * ‖x‖ := fun j x => by
      rw [norm_mul, norm_pow, Real.norm_eq_abs, norm_norm]
    rw [hpn] at hq ⊢
    have hq4 : ‖(q : ℂ)‖ ≤ 1 / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    have hqn : ‖(q : ℂ)‖ = |q| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hdec := norm_le_pow_dist_mul_of_solvesRecurrence hβ (hrec q) (hlim q) hq4 hgap
    rw [hqn] at hdec
    have hrow : (a q - d q i) * A q i = q * (recurrenceLower β (A q) i + A q (n - k)) := by
      have := hrec q i
      simp only [recurrenceOperator] at this
      rw [show i + 1 = n - k by omega] at this
      linear_combination -this
    have hL : ‖recurrenceLower β (A q) i‖ ≤ 2 * ((3 * |q|) ^ (k + 2) * ‖A q n‖) :=
      norm_recurrenceLower_le hβ (A q) (by positivity) fun j hj => by
        have := hdec j
        rwa [show Nat.dist j n = k + 2 by simp [Nat.dist]; omega] at this
    have hED : ‖E - (a q - d q i)‖ ≤ 9 * q ^ 2 := by
      rw [hdiag q i (by omega) (by omega), show E - (a q - (((2 * i + δ : ℕ) : ℂ)) ^ 2) =
        -(a q - (m : ℂ) ^ 2) by simp only [hEdef]; ring, norm_neg]
      exact ha2q
    have hD : 1 ≤ ‖a q - d q i‖ := hgap i (by omega)
    have := step_bound_sq (k := k) hrow hD hq hL hED hE
    rwa [show descendingCoefficient m k / E = descendingCoefficient m (k + 1) from
      descendingCoefficient_succ hm (by omega)] at this

/-- From `(a - b)(1 + ρ) = K q^m (1 + η)` with `ρ, η = O(q²)` to `a - b - K q^m = O(q^{m+2})`. -/
private lemma isBigO_sub_of_mul_one_add {f : ℝ → ℝ} {K C : ℝ} {m : ℕ} (hm : m ≠ 0)
    (h0 : f 0 = 0)
    (h : ∀ᶠ q in 𝓝 0, q ≠ 0 → ∃ ρ η : ℂ, ‖ρ‖ ≤ C * q ^ 2 ∧ ‖η‖ ≤ C * q ^ 2 ∧
      ((f q : ℝ) : ℂ) * (1 + ρ) = ((K * q ^ m : ℝ) : ℂ) * (1 + η)) :
    (fun q => f q - K * q ^ m) =O[𝓝 0] (fun q : ℝ => q ^ (m + 2)) := by
  have hsmall : ∀ᶠ q : ℝ in 𝓝 0, C * q ^ 2 ≤ 1 / 2 := by
    have : Tendsto (fun q : ℝ => C * q ^ 2) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun q : ℝ => C * q ^ 2) := by fun_prop
      simpa using hc.tendsto (0 : ℝ)
    exact this.eventually (ge_mem_nhds (by norm_num))
  refine IsBigO.of_bound (4 * |K| * |C|) ?_
  filter_upwards [h, hsmall] with q hq hs
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [h0, zero_pow hm]
  obtain ⟨ρ, η, hρ, hη, he⟩ := hq hq0
  have hρ2 : ‖ρ‖ ≤ 1 / 2 := hρ.trans hs
  have h1ρ : 1 / 2 ≤ ‖1 + ρ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-ρ)
    rw [sub_neg_eq_add, norm_one, norm_neg] at this
    linarith
  have key : ((f q - K * q ^ m : ℝ) : ℂ) * (1 + ρ) = ((K * q ^ m : ℝ) : ℂ) * (η - ρ) := by
    push_cast at he ⊢; linear_combination he
  have hn := congrArg norm key
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs] at hn
  have hηρ : ‖η - ρ‖ ≤ 2 * (|C| * q ^ 2) := by
    have := norm_sub_le η ρ
    have : C * q ^ 2 ≤ |C| * q ^ 2 := by gcongr; exact le_abs_self C
    linarith
  have hK : |K * q ^ m| = |K| * |q| ^ m := by rw [abs_mul, abs_pow]
  have : |f q - K * q ^ m| * (1 / 2) ≤ |K| * |q| ^ m * (2 * (|C| * q ^ 2)) := by
    calc |f q - K * q ^ m| * (1 / 2) ≤ |f q - K * q ^ m| * ‖1 + ρ‖ := by gcongr
      _ = |K * q ^ m| * ‖η - ρ‖ := hn
      _ ≤ |K| * |q| ^ m * (2 * (|C| * q ^ 2)) := by rw [hK]; gcongr
  rw [← sq_abs q] at this
  rw [pow_add, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  linarith



/-- The coefficient `descendingCoefficient` as a real number. -/
private def descendingCoefficientReal (m k : ℕ) : ℝ :=
  ((m - k - 1).factorial : ℝ) / ((k.factorial : ℝ) * ((m - 1).factorial : ℝ)) / 4 ^ k

/-- The descending real Fourier coefficient is positive. -/
private lemma descendingCoefficientReal_pos (m k : ℕ) : 0 < descendingCoefficientReal m k := by
  unfold descendingCoefficientReal; positivity

/-- The real descending coefficient embeds as the complex coefficient. -/
private lemma ofReal_descendingCoefficientReal (m k : ℕ) :
    (descendingCoefficientReal m k : ℂ) = descendingCoefficient m k := by
  simp [descendingCoefficientReal, descendingCoefficient]

/-- Relative form of an estimate `‖X - c q^s Y‖ ≤ C |q|^{s+2} ‖Y‖`. -/
private lemma exists_eq_mul_one_add {X Y : ℂ} {c C q : ℝ} {s : ℕ} (hc : 0 < c) (hq : q ≠ 0)
    (hY : Y ≠ 0) (h : ‖X - (c : ℂ) * (q : ℂ) ^ s * Y‖ ≤ C * (|q| ^ (s + 2) * ‖Y‖)) :
    ∃ u : ℂ, ‖u‖ ≤ |C| / c * q ^ 2 ∧ X = (c : ℂ) * (q : ℂ) ^ s * (1 + u) * Y := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have h0 : (c : ℂ) * (q : ℂ) ^ s * Y ≠ 0 := mul_ne_zero (mul_ne_zero hc' (pow_ne_zero _ hq')) hY
  refine ⟨(X - c * q ^ s * Y) / (c * q ^ s * Y), ?_, by field_simp; ring⟩
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 h0), norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hc.le, Real.norm_eq_abs]
  calc _ ≤ C * (|q| ^ (s + 2) * ‖Y‖) := h
    _ ≤ |C| * (|q| ^ (s + 2) * ‖Y‖) := by gcongr; exact le_abs_self C
    _ = _ := by rw [pow_add, ← sq_abs q]; field_simp

/-- `‖u + v + uv‖ ≤ (A + B + AB) q²` when `‖u‖ ≤ A q²`, `‖v‖ ≤ B q²`, `|q| ≤ 1`. -/
private lemma norm_add_add_mul_le {u v : ℂ} {A B q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : |q| ≤ 1)
    (hu : ‖u‖ ≤ A * q ^ 2) (hv : ‖v‖ ≤ B * q ^ 2) :
    ‖u + v + u * v‖ ≤ (A + B + A * B) * q ^ 2 := by
  have hq2 : q ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg q]
  have h1 : ‖u * v‖ ≤ A * B * q ^ 2 := by
    rw [norm_mul]
    calc ‖u‖ * ‖v‖ ≤ (A * q ^ 2) * (B * q ^ 2) :=
          mul_le_mul hu hv (norm_nonneg _) (by positivity)
      _ = A * B * q ^ 2 * q ^ 2 := by ring
      _ ≤ A * B * q ^ 2 * 1 := by gcongr
      _ = _ := by ring
  calc _ ≤ ‖u‖ + ‖v‖ + ‖u * v‖ := norm_add₃_le
    _ ≤ _ := by linarith

/-- The Green identity for even `m = 2n+2` in relative form. -/
private lemma eventually_green_even (n : ℕ) : ∃ C : ℝ, ∀ᶠ q in 𝓝 0, q ≠ 0 →
    ∃ ρ η : ℂ, ‖ρ‖ ≤ C * q ^ 2 ∧ ‖η‖ ≤ C * q ^ 2 ∧
      ((mathieuA (2 * n + 2) q - mathieuB (2 * n + 2) q : ℝ) : ℂ) * (1 + ρ) =
        ((2 * descendingCoefficientReal (2 * n + 2) (n + 1) *
          descendingCoefficientReal (2 * n + 2) n * q ^ (2 * n + 2) : ℝ) : ℂ) * (1 + η) := by
  have hAs : ∀ q : ℝ, SolvesRecurrence (fun i => 4 * (i : ℂ) ^ 2) 2 q (mathieuA (2 * n + 2) q)
      (fun i => mathieuFourierA (2 * n + 2) (2 * i) q) := fun q => by
    have := solvesRecurrence_mathieuFourierA_even (n + 1) q
    rwa [show 2 * (n + 1) = 2 * n + 2 by ring] at this
  have hAl : ∀ q : ℝ, Tendsto (fun i => mathieuFourierA (2 * n + 2) (2 * i) q) atTop (𝓝 0) :=
    fun q => by
      have := tendsto_mathieuFourierA_even (n + 1) q
      rwa [show 2 * (n + 1) = 2 * n + 2 by ring] at this
  have hAne : ∀ q : ℝ, ∃ i, mathieuFourierA (2 * n + 2) (2 * i) q ≠ 0 := fun q => by
    have := exists_mathieuFourierA_even_ne_zero (n + 1) q
    rwa [show 2 * (n + 1) = 2 * n + 2 by ring] at this
  have hdA : ∀ (q : ℝ) (i : ℕ), 4 * (i : ℂ) ^ 2 = (((2 * i + 0 : ℕ) : ℂ)) ^ 2 := fun q i => by
    push_cast; ring
  have hdB : ∀ (q : ℝ) (i : ℕ), (2 * (i : ℂ) + 2) ^ 2 = (((2 * i + 2 : ℕ) : ℂ)) ^ 2 :=
    fun q i => by push_cast; ring
  have haA := eventually_norm_mathieuA_sub_sq_le (2 * n + 2)
  have haB := eventually_norm_mathieuB_sub_sq_le (m := 2 * n + 2) (by omega)
  have hA2 := eventually_norm_sub_sq_le_nine_mul_sq (δ := 0) (n := n + 1) (m := 2 * n + 2)
    (by ring) (by norm_num) hAs hAl norm_four_mul_sq_sub_sq_le haA
    (fun q => by push_cast; ring) hAne
  have hB2 := eventually_norm_sub_sq_le_nine_mul_sq (δ := 2) (n := n) (m := 2 * n + 2) rfl
    (by norm_num) (solvesRecurrence_mathieuFourierB_even n) (tendsto_mathieuFourierB_even n)
    norm_two_mul_add_two_sq_sub_sq_le haB (fun q => by push_cast; ring)
    (exists_mathieuFourierB_even_ne_zero n)
  have hzA := down_isBigO_sq (δ := 0) (n := n + 1) (m := 2 * n + 2) (s := n + 1) (by ring)
    (by norm_num) hAs hAl norm_four_mul_sq_sub_sq_le haA hA2 (fun q i _ _ => hdA q i) le_rfl
    (n + 1) le_rfl
  have hyB := down_isBigO_sq (δ := 2) (n := n) (m := 2 * n + 2) (s := n) rfl (by norm_num)
    (solvesRecurrence_mathieuFourierB_even n) (tendsto_mathieuFourierB_even n)
    norm_two_mul_add_two_sq_sub_sq_le haB hB2 (fun q i _ _ => hdB q i) le_rfl n le_rfl
  obtain ⟨CA, hCA⟩ := hzA.bound
  obtain ⟨CB, hCB⟩ := hyB.bound
  set cA := descendingCoefficientReal (2 * n + 2) (n + 1) with hcA
  set cB := descendingCoefficientReal (2 * n + 2) n with hcB
  have hcA0 : 0 < cA := descendingCoefficientReal_pos _ _
  have hcB0 : 0 < cB := descendingCoefficientReal_pos _ _
  set T := ∑' j, (1 / 2 : ℝ) ^ Nat.dist j n
  have hT : 0 ≤ T := tsum_nonneg fun _ => by positivity
  have gA := eventually_one_le_norm_sub_diagonal (δ := 0) (n := n + 1) (m := 2 * n + 2)
    (a := fun q => (mathieuA (2 * n + 2) q : ℂ)) (by ring) norm_four_mul_sq_sub_sq_le haA
  have gB := eventually_one_le_norm_sub_diagonal (δ := 2) (n := n) (m := 2 * n + 2)
    (a := fun q => (mathieuB (2 * n + 2) q : ℂ)) rfl norm_two_mul_add_two_sq_sub_sq_le haB
  refine ⟨18 * T + (|CA| / cA + |CB| / cB + |CA| / cA * (|CB| / cB)), ?_⟩
  filter_upwards [hCA, hCB, gA, gB, eventually_three_mul_abs_small T hT] with q hqA hqB hgA hgB hr
  intro hq0
  obtain ⟨h8, -, gapA⟩ := hgA
  obtain ⟨-, -, gapB⟩ := hgB
  obtain ⟨hr1, hr2⟩ := hr
  set z : ℕ → ℂ := fun i => mathieuFourierA (2 * n + 2) (2 * i) q with hzdef
  set x : ℕ → ℂ := fun j => z (j + 1) with hxdef
  set y : ℕ → ℂ := fun j => mathieuFourierB (2 * n + 2) (2 * j + 2) q with hydef
  have hq4 : ‖(q : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hqn : ‖(q : ℂ)‖ = |q| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hdz := norm_le_pow_dist_mul_of_solvesRecurrence (by norm_num) (hAs q) (hAl q) hq4 gapA
  have hdy := norm_le_pow_dist_mul_of_solvesRecurrence (by norm_num)
    (solvesRecurrence_mathieuFourierB_even n q) (tendsto_mathieuFourierB_even n q) hq4 gapB
  rw [hqn] at hdz hdy
  have hdx : ∀ j, ‖x j‖ ≤ (3 * |q|) ^ Nat.dist j n * ‖x n‖ := fun j => by
    have := hdz (j + 1)
    rwa [show Nat.dist (j + 1) (n + 1) = Nat.dist j n by unfold Nat.dist; omega] at this
  have hxn : x n ≠ 0 := ne_zero_of_decay (x := z) hdz (hAne q)
  have hyn : y n ≠ 0 := ne_zero_of_decay hdy (exists_mathieuFourierB_even_ne_zero n q)
  obtain ⟨hs, hS⟩ := summable_and_norm_tsum_sub_le (x := x) (y := y) (by positivity) hr1 hdx hdy
  have hxl : Tendsto x atTop (𝓝 0) := (hAl q).comp (tendsto_add_atTop_nat 1)
  have hgreen := mul_tsum_eq (a := (mathieuA (2 * n + 2) q : ℂ))
    (b := (mathieuB (2 * n + 2) q : ℂ)) (q := q) (g := 2 * q * z 0)
    (D := fun j => (2 * (j : ℂ) + 2) ^ 2) (x := x) (y := y)
    (fun j => by
      have := hAs q (j + 1)
      simp only [recurrenceOperator] at this
      rcases j with _ | j
      · simp only [recurrenceLower, ↓reduceIte] at this ⊢
        push_cast at this ⊢
        linear_combination -this
      · simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, recurrenceLower_one_succ] at this ⊢
        simp only [recurrenceLower] at this
        push_cast at this ⊢
        linear_combination -this)
    (fun j => by
      have := solvesRecurrence_mathieuFourierB_even n q j
      simp only [recurrenceOperator] at this
      linear_combination -this)
    hxl (tendsto_mathieuFourierB_even n q) hs
  -- relative forms of the lowest coefficients
  have hpn : ∀ (j : ℕ) (w : ℂ), ‖q ^ j * ‖w‖‖ = |q| ^ j * ‖w‖ := fun j w => by
    rw [norm_mul, norm_pow, Real.norm_eq_abs, norm_norm]
  rw [hpn] at hqA hqB
  simp only [Nat.sub_self, ← ofReal_descendingCoefficientReal] at hqA hqB
  obtain ⟨u, hu, hzu⟩ := exists_eq_mul_one_add (X := z 0) (Y := x n) hcA0 hq0 hxn hqA
  obtain ⟨v, hv, hyv⟩ := exists_eq_mul_one_add (X := y 0) (Y := y n) hcB0 hq0 hyn hqB
  set P := x n * y n with hPdef
  have hP : P ≠ 0 := mul_ne_zero hxn hyn
  have hPn := norm_pos_iff.2 hP
  refine ⟨(∑' j, x j * y j - P) / P, u + v + u * v, ?_, ?_, ?_⟩
  · rw [norm_div, div_le_iff₀ hPn]
    calc _ ≤ 2 * (3 * |q|) ^ 2 * T * ‖P‖ := hS
      _ = 18 * T * q ^ 2 * ‖P‖ := by rw [mul_pow, sq_abs]; ring
      _ ≤ _ := by
        have : (0 : ℝ) ≤ |CA| / cA + |CB| / cB + |CA| / cA * (|CB| / cB) := by positivity
        gcongr; linarith
  · refine (norm_add_add_mul_le (by positivity) (by positivity) (by linarith) hu hv).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg q)
  · apply mul_right_cancel₀ hP
    rw [hzu, hyv] at hgreen
    have e1 : (1 + (∑' j, x j * y j - P) / P) * P = ∑' j, x j * y j := by field_simp; ring
    push_cast
    linear_combination ((mathieuA (2 * n + 2) q : ℂ) - mathieuB (2 * n + 2) q) * e1 + hgreen


/-- `C q² ≤ 1/2` near `0`. -/
private lemma eventually_mul_sq_le_half (C : ℝ) : ∀ᶠ q : ℝ in 𝓝 0, C * q ^ 2 ≤ 1 / 2 := by
  have : Tendsto (fun q : ℝ => C * q ^ 2) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun q : ℝ => C * q ^ 2) := by fun_prop
    simpa using hc.tendsto (0 : ℝ)
  exact this.eventually (ge_mem_nhds (by norm_num))

/-- The perturbed row-`0` product `(E + α - q)(E + β + q) = E² (1 + w)` with `w = O(q²)`. -/
private lemma exists_mul_eq_sq_mul_one_add {α β : ℂ} {E q : ℝ} (hE : E ≠ 0) (hq : |q| < 1 / 8)
    (hα : ‖α‖ ≤ 9 * q ^ 2) (hβ : ‖β‖ ≤ 9 * q ^ 2) :
    ∃ w : ℂ, ‖w‖ ≤ (18 * |E| + 9) / E ^ 2 * q ^ 2 ∧
      ((E : ℂ) + α - q) * ((E : ℂ) + β + q) = (E : ℂ) ^ 2 * (1 + w) := by
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE
  have hE2 : 0 < E ^ 2 := by positivity
  refine ⟨(E * (α + β) + (α - q) * (β + q)) / (E : ℂ) ^ 2, ?_, by field_simp; ring⟩
  have hqn : ‖(q : ℂ)‖ = |q| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hq2 : 9 * q ^ 2 ≤ 2 * |q| := by
    rw [← sq_abs]; nlinarith [abs_nonneg q]
  have h1 : ‖α - q‖ ≤ 3 * |q| := (norm_sub_le _ _).trans (by rw [hqn]; linarith)
  have h2 : ‖β + q‖ ≤ 3 * |q| := (norm_add_le _ _).trans (by rw [hqn]; linarith)
  have hab : ‖α + β‖ ≤ 18 * q ^ 2 := (norm_add_le _ _).trans (by linarith)
  have hp : ‖α - q‖ * ‖β + q‖ ≤ 9 * q ^ 2 :=
    calc ‖α - q‖ * ‖β + q‖ ≤ (3 * |q|) * (3 * |q|) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 9 * q ^ 2 := by rw [← sq_abs q]; ring
  have h : ‖(E : ℂ) * (α + β) + (α - q) * (β + q)‖ ≤ (18 * |E| + 9) * q ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hab (abs_nonneg E)]
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h hE2.le

/-- `‖(u + v + uv - w)/(1 + w)‖ ≤ 2(‖u + v + uv‖ + ‖w‖)` when `‖w‖ ≤ 1/2`. -/
private lemma norm_div_one_add_le {z w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(z - w) / (1 + w)‖ ≤ 2 * (‖z‖ + ‖w‖) := by
  have h1 : 1 / 2 ≤ ‖1 + w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-w)
    rw [sub_neg_eq_add, norm_one, norm_neg] at this
    linarith
  rw [norm_div, div_le_iff₀ (by linarith)]
  have := norm_sub_le z w
  nlinarith [norm_nonneg (z - w)]

/-- The Green identity for odd `m = 2k+3` in relative form. -/
private lemma eventually_green_odd (k : ℕ) : ∃ C : ℝ, ∀ᶠ q in 𝓝 0, q ≠ 0 →
    ∃ ρ η : ℂ, ‖ρ‖ ≤ C * q ^ 2 ∧ ‖η‖ ≤ C * q ^ 2 ∧
      ((mathieuA (2 * (k + 1) + 1) q - mathieuB (2 * (k + 1) + 1) q : ℝ) : ℂ) * (1 + ρ) =
        ((2 * (descendingCoefficientReal (2 * (k + 1) + 1) k /
          (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2 - 1)) ^ 2 * q ^ (2 * (k + 1) + 1) : ℝ) : ℂ) *
          (1 + η) := by
  set n := k + 1 with hn
  set m := 2 * n + 1 with hm
  have hdA : ∀ (q : ℝ) (i : ℕ), n - k ≤ i → i < n →
      ((2 * (i : ℂ) + 1) ^ 2 + if i = 0 then (q : ℂ) else 0) = (((2 * i + 1 : ℕ) : ℂ)) ^ 2 :=
    fun q i hi _ => by
      rw [ite_eq_right (by omega)]; push_cast; ring
  have hdB : ∀ (q : ℝ) (i : ℕ), n - k ≤ i → i < n →
      ((2 * (i : ℂ) + 1) ^ 2 - if i = 0 then (q : ℂ) else 0) = (((2 * i + 1 : ℕ) : ℂ)) ^ 2 :=
    fun q i hi _ => by
      rw [ite_eq_right (by omega)]; push_cast; ring
  have haA := eventually_norm_mathieuA_sub_sq_le m
  have haB := eventually_norm_mathieuB_sub_sq_le (m := m) (by omega)
  have hA2 := eventually_norm_sub_sq_le_nine_mul_sq (δ := 1) (n := n) (m := m) rfl
    (by norm_num) (solvesRecurrence_mathieuFourierA_odd n) (tendsto_mathieuFourierA_odd n)
    norm_odd_sq_add_ite_sub_sq_le haA
    (fun q => by rw [ite_eq_right (by omega), hm]; push_cast; ring)
    (exists_mathieuFourierA_odd_ne_zero n)
  have hB2 := eventually_norm_sub_sq_le_nine_mul_sq (δ := 1) (n := n) (m := m) rfl
    (by norm_num) (solvesRecurrence_mathieuFourierB_odd n) (tendsto_mathieuFourierB_odd n)
    norm_odd_sq_sub_ite_sub_sq_le haB
    (fun q => by rw [ite_eq_right (by omega), hm]; push_cast; ring)
    (exists_mathieuFourierB_odd_ne_zero n)
  have hxA := down_isBigO_sq (δ := 1) (n := n) (m := m) (s := k) rfl (by norm_num)
    (solvesRecurrence_mathieuFourierA_odd n) (tendsto_mathieuFourierA_odd n)
    norm_odd_sq_add_ite_sub_sq_le haA hA2 hdA (by omega) k le_rfl
  have hyB := down_isBigO_sq (δ := 1) (n := n) (m := m) (s := k) rfl (by norm_num)
    (solvesRecurrence_mathieuFourierB_odd n) (tendsto_mathieuFourierB_odd n)
    norm_odd_sq_sub_ite_sub_sq_le haB hB2 hdB (by omega) k le_rfl
  obtain ⟨CA, hCA⟩ := hxA.bound
  obtain ⟨CB, hCB⟩ := hyB.bound
  set c := descendingCoefficientReal m k with hc
  have hc0 : 0 < c := descendingCoefficientReal_pos _ _
  set E : ℝ := ((m : ℕ) : ℝ) ^ 2 - 1 with hE
  have hE0 : E ≠ 0 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by norm_cast; omega
    simp only [hE]; nlinarith
  set T := ∑' j, (1 / 2 : ℝ) ^ Nat.dist j n
  have hT : 0 ≤ T := tsum_nonneg fun _ => by positivity
  have gA := eventually_one_le_norm_sub_diagonal (δ := 1) (n := n) (m := m)
    (a := fun q => (mathieuA m q : ℂ)) rfl norm_odd_sq_add_ite_sub_sq_le haA
  have gB := eventually_one_le_norm_sub_diagonal (δ := 1) (n := n) (m := m)
    (a := fun q => (mathieuB m q : ℂ)) rfl norm_odd_sq_sub_ite_sub_sq_le haB
  set W := (18 * |E| + 9) / E ^ 2
  set U := |CA| / c + |CB| / c + |CA| / c * (|CB| / c)
  refine ⟨18 * T + 2 * (U + W), ?_⟩
  filter_upwards [hCA, hCB, gA, gB, eventually_three_mul_abs_small T hT, hA2, hB2,
    eventually_mul_sq_le_half W] with q hqA hqB hgA hgB hr hA2q hB2q hWq
  intro hq0
  obtain ⟨h8, -, gapA⟩ := hgA
  obtain ⟨-, -, gapB⟩ := hgB
  obtain ⟨hr1, hr2⟩ := hr
  set x : ℕ → ℂ := fun j => mathieuFourierA m (2 * j + 1) q with hxdef
  set y : ℕ → ℂ := fun j => mathieuFourierB m (2 * j + 1) q with hydef
  have hq4 : ‖(q : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hqn : ‖(q : ℂ)‖ = |q| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hdx := norm_le_pow_dist_mul_of_solvesRecurrence (by norm_num)
    (solvesRecurrence_mathieuFourierA_odd n q) (tendsto_mathieuFourierA_odd n q) hq4 gapA
  have hdy := norm_le_pow_dist_mul_of_solvesRecurrence (by norm_num)
    (solvesRecurrence_mathieuFourierB_odd n q) (tendsto_mathieuFourierB_odd n q) hq4 gapB
  rw [hqn] at hdx hdy
  have hxn : x n ≠ 0 := ne_zero_of_decay hdx (exists_mathieuFourierA_odd_ne_zero n q)
  have hyn : y n ≠ 0 := ne_zero_of_decay hdy (exists_mathieuFourierB_odd_ne_zero n q)
  obtain ⟨hs, hS⟩ := summable_and_norm_tsum_sub_le (x := x) (y := y) (by positivity) hr1 hdx hdy
  have hgreen := mul_tsum_eq (a := (mathieuA m q : ℂ))
    (b := (mathieuB m q : ℂ)) (q := q) (g := 2 * q * x 0)
    (D := fun j => (2 * (j : ℂ) + 1) ^ 2 - if j = 0 then (q : ℂ) else 0) (x := x) (y := y)
    (fun j => by
      have := solvesRecurrence_mathieuFourierA_odd n q j
      simp only [recurrenceOperator] at this
      rcases j with _ | j
      · simp only [↓reduceIte] at this ⊢; linear_combination -this
      · simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, sub_zero] at this ⊢
        linear_combination -this)
    (fun j => by
      have := solvesRecurrence_mathieuFourierB_odd n q j
      simp only [recurrenceOperator] at this
      linear_combination -this)
    (tendsto_mathieuFourierA_odd n q) (tendsto_mathieuFourierB_odd n q) hs
  have hx0 : ((mathieuA m q : ℂ) - 1 - q) * x 0 = q * x 1 := by
    have := solvesRecurrence_mathieuFourierA_odd n q 0
    simp only [recurrenceOperator, recurrenceLower, ↓reduceIte] at this
    push_cast at this ⊢
    linear_combination -this
  have hy0 : ((mathieuB m q : ℂ) - 1 + q) * y 0 = q * y 1 := by
    have := solvesRecurrence_mathieuFourierB_odd n q 0
    simp only [recurrenceOperator, recurrenceLower, ↓reduceIte] at this
    push_cast at this ⊢
    linear_combination -this
  have hpn : ∀ (j : ℕ) (w : ℂ), ‖q ^ j * ‖w‖‖ = |q| ^ j * ‖w‖ := fun j w => by
    rw [norm_mul, norm_pow, Real.norm_eq_abs, norm_norm]
  rw [hpn] at hqA hqB
  simp only [show n - k = 1 by omega, ← ofReal_descendingCoefficientReal] at hqA hqB
  obtain ⟨u, hu, hxu⟩ := exists_eq_mul_one_add (X := x 1) (Y := x n) hc0 hq0 hxn hqA
  obtain ⟨v, hv, hyv⟩ := exists_eq_mul_one_add (X := y 1) (Y := y n) hc0 hq0 hyn hqB
  obtain ⟨w, hw, hQ⟩ := exists_mul_eq_sq_mul_one_add (α := (mathieuA m q : ℂ) - (m : ℂ) ^ 2)
    (β := (mathieuB m q : ℂ) - (m : ℂ) ^ 2) hE0 h8 hA2q hB2q
  have hw2 : ‖w‖ ≤ 1 / 2 := hw.trans hWq
  have h1w : (1 : ℂ) + w ≠ 0 := by
    intro h
    have : ‖w‖ = 1 := by rw [show w = -1 by linear_combination h]; simp
    linarith
  have huv := norm_add_add_mul_le (by positivity) (by positivity) (by linarith) hu hv
  set P := x n * y n with hPdef
  have hP : P ≠ 0 := mul_ne_zero hxn hyn
  have hPn := norm_pos_iff.2 hP
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE0
  refine ⟨(∑' j, x j * y j - P) / P, (u + v + u * v - w) / (1 + w), ?_, ?_, ?_⟩
  · rw [norm_div, div_le_iff₀ hPn]
    calc _ ≤ 2 * (3 * |q|) ^ 2 * T * ‖P‖ := hS
      _ = 18 * T * q ^ 2 * ‖P‖ := by rw [mul_pow, sq_abs]; ring
      _ ≤ _ := by
        have : (0 : ℝ) ≤ 2 * (U + W) := by positivity
        gcongr; linarith
  · refine (norm_div_one_add_le hw2).trans ?_
    have : (0 : ℝ) ≤ 18 * T * q ^ 2 := by positivity
    nlinarith
  · have hEm : (E : ℂ) = (m : ℂ) ^ 2 - 1 := by simp only [hE]; push_cast; ring
    have hQ' : ((mathieuA m q : ℂ) - 1 - q) * ((mathieuB m q : ℂ) - 1 + q) =
        (E : ℂ) ^ 2 * (1 + w) := by
      rw [← hQ, hEm]; ring
    have e1 : (1 + (∑' j, x j * y j - P) / P) * P = ∑' j, x j * y j := by field_simp; ring
    have hη : (1 + u) * (1 + v) = (1 + w) * (1 + (u + v + u * v - w) / (1 + w)) := by
      field_simp; ring
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hP h1w) (pow_ne_zero 2 hE'))
    set S := ∑' j, x j * y j
    calc ((mathieuA m q - mathieuB m q : ℝ) : ℂ) * (1 + (S - P) / P) * (P * (1 + w) * E ^ 2)
        = 2 * q * (x 0 * y 0 * (((mathieuA m q : ℂ) - 1 - q) * ((mathieuB m q : ℂ) - 1 + q)))
          := by
          push_cast
          linear_combination ((mathieuA m q : ℂ) - mathieuB m q) * (1 + w) * (E : ℂ) ^ 2 * e1 +
            (1 + w) * (E : ℂ) ^ 2 * hgreen - 2 * q * x 0 * y 0 * hQ'
      _ = 2 * q ^ 3 * (x 1 * y 1) := by
          linear_combination 2 * q * (((mathieuB m q : ℂ) - 1 + q) * y 0 * hx0 + q * x 1 * hy0)
      _ = 2 * q ^ 3 * (c * q ^ k) ^ 2 * ((1 + u) * (1 + v)) * P := by rw [hxu, hyv]; ring
      _ = _ := by
          rw [hη]; push_cast; field_simp; ring

/-- The Green identity for `m = 1` in relative form. -/
private lemma eventually_green_one : ∃ C : ℝ, ∀ᶠ q in 𝓝 0, q ≠ 0 →
    ∃ ρ η : ℂ, ‖ρ‖ ≤ C * q ^ 2 ∧ ‖η‖ ≤ C * q ^ 2 ∧
      ((mathieuA 1 q - mathieuB 1 q : ℝ) : ℂ) * (1 + ρ) = ((2 * q ^ 1 : ℝ) : ℂ) * (1 + η) := by
  set T := ∑' j, (1 / 2 : ℝ) ^ Nat.dist j 0
  have hT : 0 ≤ T := tsum_nonneg fun _ => by positivity
  have gA := eventually_one_le_norm_sub_diagonal (δ := 1) (n := 0) (m := 2 * 0 + 1)
    (a := fun q => (mathieuA (2 * 0 + 1) q : ℂ)) rfl norm_odd_sq_add_ite_sub_sq_le
    (eventually_norm_mathieuA_sub_sq_le _)
  have gB := eventually_one_le_norm_sub_diagonal (δ := 1) (n := 0) (m := 2 * 0 + 1)
    (a := fun q => (mathieuB (2 * 0 + 1) q : ℂ)) rfl norm_odd_sq_sub_ite_sub_sq_le
    (eventually_norm_mathieuB_sub_sq_le (by omega))
  refine ⟨18 * T, ?_⟩
  filter_upwards [gA, gB, eventually_three_mul_abs_small T hT] with q hgA hgB hr
  intro _
  obtain ⟨h8, -, gapA⟩ := hgA
  obtain ⟨-, -, gapB⟩ := hgB
  obtain ⟨hr1, -⟩ := hr
  set x : ℕ → ℂ := fun j => mathieuFourierA (2 * 0 + 1) (2 * j + 1) q with hxdef
  set y : ℕ → ℂ := fun j => mathieuFourierB (2 * 0 + 1) (2 * j + 1) q with hydef
  have hq4 : ‖(q : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hqn : ‖(q : ℂ)‖ = |q| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hdx := norm_le_pow_dist_mul_of_solvesRecurrence (by norm_num)
    (solvesRecurrence_mathieuFourierA_odd 0 q) (tendsto_mathieuFourierA_odd 0 q) hq4 gapA
  have hdy := norm_le_pow_dist_mul_of_solvesRecurrence (by norm_num)
    (solvesRecurrence_mathieuFourierB_odd 0 q) (tendsto_mathieuFourierB_odd 0 q) hq4 gapB
  rw [hqn] at hdx hdy
  have hxn : x 0 ≠ 0 := ne_zero_of_decay hdx (exists_mathieuFourierA_odd_ne_zero 0 q)
  have hyn : y 0 ≠ 0 := ne_zero_of_decay hdy (exists_mathieuFourierB_odd_ne_zero 0 q)
  obtain ⟨hs, hS⟩ := summable_and_norm_tsum_sub_le (x := x) (y := y) (by positivity) hr1 hdx hdy
  have hgreen := mul_tsum_eq (a := (mathieuA (2 * 0 + 1) q : ℂ))
    (b := (mathieuB (2 * 0 + 1) q : ℂ)) (q := q) (g := 2 * q * x 0)
    (D := fun j => (2 * (j : ℂ) + 1) ^ 2 - if j = 0 then (q : ℂ) else 0) (x := x) (y := y)
    (fun j => by
      have := solvesRecurrence_mathieuFourierA_odd 0 q j
      simp only [recurrenceOperator] at this
      rcases j with _ | j
      · simp only [↓reduceIte] at this ⊢; linear_combination -this
      · simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, sub_zero] at this ⊢
        linear_combination -this)
    (fun j => by
      have := solvesRecurrence_mathieuFourierB_odd 0 q j
      simp only [recurrenceOperator] at this
      linear_combination -this)
    (tendsto_mathieuFourierA_odd 0 q) (tendsto_mathieuFourierB_odd 0 q) hs
  set P := x 0 * y 0 with hPdef
  have hP : P ≠ 0 := mul_ne_zero hxn hyn
  have hPn := norm_pos_iff.2 hP
  refine ⟨(∑' j, x j * y j - P) / P, 0, ?_, by simp; positivity, ?_⟩
  · rw [norm_div, div_le_iff₀ hPn]
    calc _ ≤ 2 * (3 * |q|) ^ 2 * T * ‖P‖ := hS
      _ = _ := by rw [mul_pow, sq_abs]; ring
  · apply mul_right_cancel₀ hP
    have e1 : (1 + (∑' j, x j * y j - P) / P) * P = ∑' j, x j * y j := by field_simp; ring
    push_cast
    linear_combination ((mathieuA (2 * 0 + 1) q : ℂ) - mathieuB (2 * 0 + 1) q) * e1 + hgreen


/-- The constant of 28.6.15 for even `m = 2n+2`. -/
private lemma descendingCoefficientReal_mul_even (n : ℕ) :
    2 * descendingCoefficientReal (2 * n + 2) (n + 1) * descendingCoefficientReal (2 * n + 2) n =
      2 / (2 ^ (2 * n + 2 - 1) * ((2 * n + 2 - 1).factorial : ℝ)) ^ 2 := by
  unfold descendingCoefficientReal
  rw [show 2 * n + 2 - (n + 1) - 1 = n by omega, show 2 * n + 2 - n - 1 = n + 1 by omega,
    show 2 * n + 2 - 1 = 2 * n + 1 by omega]
  have h1 : ((n + 1).factorial : ℝ) = (n + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [h1]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  have : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
  simp only [← pow_mul, ← pow_add]
  ring_nf

/-- The constant of 28.6.15 for odd `m = 2k+3`. -/
private lemma descendingCoefficientReal_odd (k : ℕ) :
    2 * (descendingCoefficientReal (2 * (k + 1) + 1) k /
      (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ 2 - 1)) ^ 2 =
      2 / (2 ^ (2 * (k + 1) + 1 - 1) * ((2 * (k + 1) + 1 - 1).factorial : ℝ)) ^ 2 := by
  unfold descendingCoefficientReal
  rw [show 2 * (k + 1) + 1 - k - 1 = k + 2 by omega,
    show 2 * (k + 1) + 1 - 1 = 2 * k + 2 by omega]
  have h1 : ((k + 2).factorial : ℝ) = (k + 2) * ((k + 1) * (k.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [h1]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  have : ((2 * k + 2).factorial : ℝ) ≠ 0 := by positivity
  have : ((((2 * (k + 1) + 1 : ℕ) : ℝ)) ^ 2 - 1) = 4 * (k + 1) * (k + 2) := by push_cast; ring
  rw [this]
  field_simp
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
  simp only [← pow_mul, ← pow_add]
  ring_nf

end SmallQFourier

open SmallQFourier in
/-- `a_m(q) - b_m(q) - 2 q^m/(2^{m-1}(m-1)!)² = O(q^{m+2})` as `q → 0`, `m ≥ 1`
(DLMF 28.6.15). -/
theorem isBigO_mathieuA_sub_mathieuB_sub {m : ℕ} (hm : m ≠ 0) :
    (fun q : ℝ => mathieuA m q - mathieuB m q -
      2 / (2 ^ (m - 1) * ((m - 1).factorial : ℝ)) ^ 2 * q ^ m) =O[𝓝 0]
      (fun q : ℝ => q ^ (m + 2)) := by
  have h0 : mathieuA m 0 - mathieuB m 0 = 0 := by
    rw [mathieuA_zero, mathieuB_zero hm, sub_self]
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [show 2 * (n + 1) = 2 * n + 2 by ring] at h0 ⊢
    obtain ⟨C, hC⟩ := eventually_green_even n
    rw [← descendingCoefficientReal_mul_even]
    exact isBigO_sub_of_mul_one_add (f := fun q => mathieuA _ q - mathieuB _ q) (C := C)
      (by omega) h0 hC
  · rcases n with _ | k
    · obtain ⟨C, hC⟩ := eventually_green_one
      simp only [mul_zero, zero_add, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
        mul_one, one_pow, div_one] at h0 ⊢
      exact isBigO_sub_of_mul_one_add (f := fun q => mathieuA 1 q - mathieuB 1 q) (C := C)
        one_ne_zero h0 hC
    · obtain ⟨C, hC⟩ := eventually_green_odd k
      rw [← descendingCoefficientReal_odd]
      exact isBigO_sub_of_mul_one_add (f := fun q => mathieuA _ q - mathieuB _ q) (C := C)
        (by omega) h0 hC

/-- DLMF 28.6.15 in the form `a_m - b_m = 2q^m/(2^{m-1}(m-1)!)² (1 + ε(q))`, `ε = O(q²)`. -/
theorem exists_mathieuA_sub_mathieuB_eq {m : ℕ} (hm : m ≠ 0) :
    ∃ ε : ℝ → ℝ, ε =O[𝓝 0] (fun q => q ^ 2) ∧ ∀ q : ℝ,
      mathieuA m q - mathieuB m q =
        2 * q ^ m / (2 ^ (m - 1) * ((m - 1).factorial : ℝ)) ^ 2 * (1 + ε q) := by
  set K : ℝ := 2 / (2 ^ (m - 1) * ((m - 1).factorial : ℝ)) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set g := fun q : ℝ => mathieuA m q - mathieuB m q - K * q ^ m
  obtain ⟨C, hC⟩ := (isBigO_mathieuA_sub_mathieuB_sub hm).bound
  refine ⟨fun q => if q = 0 then 0 else g q / (K * q ^ m), ?_, fun q => ?_⟩
  · refine IsBigO.of_bound (|C| / K) ?_
    filter_upwards [hC] with q hq
    split_ifs with h0
    · simp only [norm_zero]; positivity
    have hqm : 0 < |q| ^ m := pow_pos (abs_pos.2 h0) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hK0, abs_pow,
      div_le_iff₀ (mul_pos hK0 hqm), abs_pow, sq_abs]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, pow_add] at hq
    calc |g q| ≤ C * (|q| ^ m * |q| ^ 2) := hq
      _ ≤ |C| * (|q| ^ m * |q| ^ 2) := by gcongr; exact le_abs_self C
      _ = _ := by rw [sq_abs]; field_simp
  · dsimp only
    split_ifs with h0
    · subst h0
      rw [mathieuA_zero, mathieuB_zero hm, zero_pow hm]; ring
    · have : K * q ^ m ≠ 0 := mul_ne_zero hK0.ne' (pow_ne_zero _ h0)
      rw [show 2 * q ^ m / (2 ^ (m - 1) * ((m - 1).factorial : ℝ)) ^ 2 = K * q ^ m by
        rw [hK]; ring]
      simp only [g]
      field_simp
      ring

end DLMF.Mathieu
