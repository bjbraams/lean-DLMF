module

public import DLMF.Spheroidal.Basic.EquationAndSpectralData
public import DLMF.Spheroidal.Spectrum.FrobeniusSeries
import DLMF.Spheroidal.Existence
public import DLMF.Core.Basic
public import DLMFMathlib.Analysis.ContinuedFraction.ConvergenceCriteria
import DLMF.Spheroidal.Parity
import DLMFMathlib.Order.Set.NthLeast
import DLMF.Spheroidal.Angular.FirstKind
import DLMF.Legendre.FourierTools
import DLMFMathlib.Analysis.SpecificLimits.PoincarePerron
import DLMF.Spheroidal.LegendreSeries

/-!
# Roots of the spheroidal continued-fraction equation are eigenvalues (helpers)

The two choices of recurrence use power or Legendre coefficients. With a nonzero finite
denominator and a convergent infinite tail, `spheroidal_eigenvalue_of_continuedFraction_root`
identifies each
real root at index `p` with an eigenvalue of degree `m + p % 2 + 2j` for some natural `j`.
-/

public noncomputable section

open Complex Set Filter
open scoped Topology Real

namespace DLMF.Spheroidal

/-- **The index of a spectral value from the parity of its eigenfunction**: if the factor
equation at `λ` has a nonzero entire solution `g` with `g'(0) = 0` (`q = 0`) or `g(0) = 0`
(`q = 1`), then `λ = λ^m_{m+q+2j}(γ²)` for some `j`. -/
theorem exists_eq_spheroidalEigenvalue_of_factor {m : ℕ} {γ2 lam : ℝ} {g : ℂ → ℂ}
    (hg : IsSpheroidalFactor m γ2 lam g) (hne : g ≠ 0) {q : ℕ} (hq : q < 2)
    (h0 : q = 1 → g 0 = 0) (h1 : q = 0 → deriv g 0 = 0) :
    ∃ j : ℕ, lam = spheroidalEigenvalue (m + q + 2 * j) m γ2 := by
  obtain ⟨hd, hs⟩ := isSpheroidalFactor_iff.1 hg
  have hl : lam ∈ factorSpectrum m γ2 := ⟨g, hd, hs, hne⟩
  have hfin := factorSpectrum_inter_Iio_finite m γ2 lam
  set k := (factorSpectrum m γ2 ∩ Iio lam).ncard
  have hk : (factorSpectrum m γ2 ∩ Iio lam).encard = k := hfin.cast_ncard_eq.symm
  have hpar := frobeniusRealDeriv_zero_eq_zero_iff_even m γ2 k lam hl hk
  have hdata := isFactorSolution_data_of_parity hl hd hs
  have hkq : k % 2 = q := by
    rcases Nat.even_or_odd k with he | ho
    · have hY := hpar.2 he
      have := hdata.1 hY
      by_contra hc
      have hq1 : q = 1 := by have := Nat.even_iff.1 he; omega
      exact hne (isFactorSolution_eq_zero_of_data_zero hd hs (h0 hq1) this)
    · have hY : frobeniusSolutionRealDeriv m γ2 lam 0 ≠ 0 := fun h =>
        (Nat.not_even_iff_odd.2 ho) (hpar.1 h)
      have := hdata.2 hY
      by_contra hc
      have hq0 : q = 0 := by have := Nat.odd_iff.1 ho; omega
      exact hne (isFactorSolution_eq_zero_of_data_zero hd hs this (h1 hq0))
  refine ⟨k / 2, ?_⟩
  have hn : m + q + 2 * (k / 2) = m + k := by omega
  rw [hn]
  obtain ⟨hmem, hcard⟩ := spheroidalEigenvalue_spec (n := m + k) (m := m) (by omega) γ2
  rw [spheroidalSpectrum_eq_factorSpectrum] at hmem hcard
  rw [Nat.add_sub_cancel_left] at hcard
  exact Set.eq_of_encard_inter_Iio_eq hl hmem hk hcard


/-! ### Convergents from a fundamental pair -/

/-- The Casoratian of two backward solutions of `w_k = b_k w_{k+1} + a_{k+1} w_{k+2}` satisfies
`W_k = -a_{k+1} W_{k+1}`. -/
theorem casoratian_backward {a b u d : ℕ → ℂ}
    (hu : ∀ k, u k = b k * u (k + 1) + a (k + 1) * u (k + 2))
    (hd : ∀ k, d k = b k * d (k + 1) + a (k + 1) * d (k + 2)) (k : ℕ) :
    u k * d (k + 1) - u (k + 1) * d k =
      -a (k + 1) * (u (k + 1) * d (k + 2) - u (k + 2) * d (k + 1)) := by
  rw [hu k, hd k]; ring

/-- The project's convergents agree with Mathlib's when no partial numerator vanishes. -/
theorem continuedFractionTail_eq_convs {a b : ℕ → ℂ} (ha : ∀ k, a k ≠ 0) (N : ℕ) :
    DLMF.Core.continuedFractionTail a b 0 N = (GenContFract.ofFun 0 a b).convs N := by
  have := DLMF.Legendre.ContinuedFraction.continuants_eq (b := b) (K := N)
    (fun k _ _ => ha k) N le_rfl
  simp only [DLMF.Core.continuedFractionTail, this]
  rfl

/-- The `(N+1)`-th convergent of `a₀/(b₀ + a₁/(b₁ + ⋯))` is `a₀ s₁/s₀` for the backward solution
`s = u_{N+2} d - d_{N+2} u` vanishing at `N + 2`, when the Casoratian of `u, d` does not vanish
at `N + 1`. -/
theorem continuedFractionTail_succ_eq {a b u d : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
    (hu : ∀ k, u k = b k * u (k + 1) + a (k + 1) * u (k + 2))
    (hd : ∀ k, d k = b k * d (k + 1) + a (k + 1) * d (k + 2)) (N : ℕ)
    (hW : u (N + 1) * d (N + 2) - u (N + 2) * d (N + 1) ≠ 0) :
    DLMF.Core.continuedFractionTail a b 0 (N + 1) =
      a 0 * (u (N + 2) * d 1 - d (N + 2) * u 1) / (u (N + 2) * d 0 - d (N + 2) * u 0) := by
  set s : ℕ → ℂ := fun k => u (N + 2) * d k - d (N + 2) * u k
  have hs : ∀ k ≤ N, s k = b k * s (k + 1) + a (k + 1) * s (k + 2) := fun k _ => by
    simp only [s]; rw [hu k, hd k]; ring
  obtain ⟨h1, h2⟩ := GenContFract.ofFun_backward_invariant_of_le (h := (0 : ℂ)) N hs
  have hs2 : s (N + 2) = 0 := by simp only [s]; ring
  have hs1 : s (N + 1) ≠ 0 := fun h => hW (by simp only [s] at h; linear_combination -h)
  rw [hs2, mul_zero, add_zero, zero_mul, add_zero] at h1
  rw [hs2, mul_zero, add_zero] at h2
  rw [continuedFractionTail_eq_convs ha]
  change (GenContFract.ofFun 0 a b).nums (N + 1) / (GenContFract.ofFun 0 a b).dens (N + 1) = _
  rw [eq_div_of_mul_eq hs1 h1, eq_div_of_mul_eq hs1 h2, div_div_div_cancel_right₀ hs1]


/-- **Value of a convergent continued fraction** (Pincherle): if `u, d` are backward solutions
of `w_k = b_k w_{k+1} + a_{k+1} w_{k+2}` (`a_k ≠ 0`) with nonvanishing Casoratian, `u, d`
eventually nonzero and `u_k/d_k → 0`, and the continued fraction `a₀/(b₀ + a₁/(b₁ + ⋯))`
converges to `v`, then `u₀ ≠ 0` and `v = a₀ u₁/u₀`. -/
theorem eq_of_hasContinuedFraction_of_minimal {a b u d : ℕ → ℂ} (ha : ∀ k, a k ≠ 0)
    (hu : ∀ k, u k = b k * u (k + 1) + a (k + 1) * u (k + 2))
    (hd : ∀ k, d k = b k * d (k + 1) + a (k + 1) * d (k + 2))
    (hW : ∀ k, u k * d (k + 1) - u (k + 1) * d k ≠ 0)
    (huev : ∀ᶠ k in atTop, u k ≠ 0) (hdev : ∀ᶠ k in atTop, d k ≠ 0)
    (hud : Tendsto (fun k => u k / d k) atTop (𝓝 0)) {v : ℂ}
    (hv : DLMF.Core.HasContinuedFraction a b v) :
    u 0 ≠ 0 ∧ v = a 0 * u 1 / u 0 := by
  set ρ : ℕ → ℂ := fun N => u (N + 2) / d (N + 2)
  have hρ : Tendsto ρ atTop (𝓝 0) := hud.comp (tendsto_add_atTop_nat 2)
  have hF : Tendsto (fun N => DLMF.Core.continuedFractionTail a b 0 (N + 1)) atTop (𝓝 v) :=
    hv.comp (tendsto_add_atTop_nat 1)
  have hd2 : ∀ᶠ N in atTop, d (N + 2) ≠ 0 := tendsto_add_atTop_nat 2 hdev
  have hu2 : ∀ᶠ N in atTop, u (N + 2) ≠ 0 := tendsto_add_atTop_nat 2 huev
  have hFe : ∀ᶠ N in atTop, DLMF.Core.continuedFractionTail a b 0 (N + 1) =
      a 0 * (ρ N * d 1 - u 1) / (ρ N * d 0 - u 0) := by
    filter_upwards [hd2] with N hN
    rw [continuedFractionTail_succ_eq ha hu hd N (hW (N + 1))]
    have e1 : a 0 * (ρ N * d 1 - u 1) = a 0 * (u (N + 2) * d 1 - d (N + 2) * u 1) / d (N + 2) := by
      simp only [ρ]; field_simp
    have e2 : ρ N * d 0 - u 0 = (u (N + 2) * d 0 - d (N + 2) * u 0) / d (N + 2) := by
      simp only [ρ]; field_simp
    rw [e1, e2, div_div_div_cancel_right₀ hN]
  by_cases hu0 : u 0 = 0
  · exfalso
    have hW0 := hW 0
    rw [hu0, zero_mul, zero_sub] at hW0
    have hu1 : u 1 ≠ 0 := fun h => hW0 (by rw [h, zero_mul, neg_zero])
    have hd0 : d 0 ≠ 0 := fun h => hW0 (by rw [h, mul_zero, neg_zero])
    have hL : Tendsto (fun N => DLMF.Core.continuedFractionTail a b 0 (N + 1) * (ρ N * d 0))
        atTop (𝓝 (v * (0 * d 0))) := hF.mul (hρ.mul_const _)
    have hR : Tendsto (fun N => a 0 * (ρ N * d 1 - u 1)) atTop (𝓝 (a 0 * (0 * d 1 - u 1))) :=
      ((hρ.mul_const _).sub_const _).const_mul _
    have heq : (fun N => DLMF.Core.continuedFractionTail a b 0 (N + 1) * (ρ N * d 0)) =ᶠ[atTop]
        fun N => a 0 * (ρ N * d 1 - u 1) := by
      filter_upwards [hFe, hd2, hu2] with N hN h1 h2
      have hρ0 : ρ N * d 0 ≠ 0 := mul_ne_zero (div_ne_zero h2 h1) hd0
      rw [hN, hu0, sub_zero, div_mul_cancel₀ _ hρ0]
    have := tendsto_nhds_unique (hL.congr' heq) hR
    simp only [zero_mul, mul_zero, zero_sub, mul_neg] at this
    exact mul_ne_zero (ha 0) hu1 (neg_eq_zero.1 this.symm)
  refine ⟨hu0, ?_⟩
  have hG : Tendsto (fun N => a 0 * (ρ N * d 1 - u 1) / (ρ N * d 0 - u 0)) atTop
      (𝓝 (a 0 * (0 * d 1 - u 1) / (0 * d 0 - u 0))) :=
    (((hρ.mul_const _).sub_const _).const_mul _).div ((hρ.mul_const _).sub_const _)
      (by simpa using hu0)
  have := tendsto_nhds_unique (hF.congr' hFe) hG
  simp only [this, zero_mul, zero_sub, mul_neg, neg_div_neg_eq]


/-- The determinant formula `A_{n+1} B_n - A_n B_{n+1} = (-1)^n a₀ ⋯ a_n` for the convergents
of `a₀/(b₀ + a₁/(b₁ + ⋯))`. -/
theorem ofFun_det (a b : ℕ → ℂ) (n : ℕ) :
    (GenContFract.ofFun 0 a b).nums (n + 1) * (GenContFract.ofFun 0 a b).dens n -
        (GenContFract.ofFun 0 a b).nums n * (GenContFract.ofFun 0 a b).dens (n + 1) =
      (-1) ^ n * ∏ k ∈ Finset.range (n + 1), a k := by
  induction n with
  | zero =>
    simp [GenContFract.ofFun_nums_one, GenContFract.ofFun_nums_zero,
      GenContFract.ofFun_dens_zero]
  | succ n ih =>
    rw [GenContFract.ofFun_nums_add_two, GenContFract.ofFun_dens_add_two,
      Finset.prod_range_succ, pow_succ]
    linear_combination (-a (n + 1)) * ih

/-- The bottom equation from the value of a finite continued fraction: if `w` solves
`w_k = b_k w_{k+1} + a_{k+1} w_{k+2}` for `k + 2 ≤ N`, `w₀ ≠ 0`, `B_N ≠ 0`, the partial numerators
`a₀, …, a_{N-1}` do not vanish and `A_N/B_N = a₀ w₁/w₀`, then `w_{N-1} = b_{N-1} w_N`. -/
theorem bottom_of_convs_eq {a b w : ℕ → ℂ} {N : ℕ} (hN : 1 ≤ N) (ha : ∀ k, k < N → a k ≠ 0)
    (hw : ∀ k, k + 2 ≤ N → w k = b k * w (k + 1) + a (k + 1) * w (k + 2))
    (hdens : (GenContFract.ofFun 0 a b).dens N ≠ 0) (hw0 : w 0 ≠ 0)
    (hval : (GenContFract.ofFun 0 a b).nums N / (GenContFract.ofFun 0 a b).dens N =
      a 0 * w 1 / w 0) :
    w (N - 1) = b (N - 1) * w N := by
  set A := (GenContFract.ofFun 0 a b).nums
  set B := (GenContFract.ofFun 0 a b).dens
  set E := w (N - 1) - b (N - 1) * w N
  have hI : A N * w N + A (N - 1) * E = a 0 * w 1 ∧ B N * w N + B (N - 1) * E = w 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rcases m with _ | m
    · simp only [E, A, B, zero_add, Nat.sub_self]
      rw [GenContFract.ofFun_nums_one, GenContFract.ofFun_nums_zero,
        GenContFract.ofFun_dens_one, GenContFract.ofFun_dens_zero]
      constructor <;> ring
    · obtain ⟨h1, h2⟩ := GenContFract.ofFun_backward_invariant_of_le (h := (0 : ℂ)) (w := w) m
        (fun k hk => hw k (by omega))
      simp only [E, A, B, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 = m + 2 by omega,
        GenContFract.ofFun_nums_add_two, GenContFract.ofFun_dens_add_two]
      constructor
      · linear_combination h1
      · linear_combination h2
  have hdet := ofFun_det a b (N - 1)
  rw [show N - 1 + 1 = N by omega] at hdet
  have hprod : (-1 : ℂ) ^ (N - 1) * ∏ k ∈ Finset.range N, a k ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Finset.prod_ne_zero_iff.2 fun k hk => ha k (Finset.mem_range.1 hk))
  have hAN : A N = a 0 * w 1 / w 0 * B N := by
    rw [← hval]; field_simp
  set c := a 0 * w 1 / w 0
  have hc : c * w 0 = a 0 * w 1 := by simp only [c]; field_simp
  have hE : E * (A N * B (N - 1) - A (N - 1) * B N) = 0 := by
    rw [hAN] at hI ⊢
    obtain ⟨h1, h2⟩ := hI
    linear_combination (-B N) * h1 + (c * B N) * h2 + B N * hc
  rw [hdet] at hE
  have := (mul_eq_zero.1 hE).resolve_right hprod
  simp only [E] at this
  linear_combination this


/-! ### The right side of 30.3.5 -/

/-- Rescaling a solution of `α_j d_{j+2} + (β_j - λ) d_j + γ_j d_{j-2} = 0` along `j = p + 2i`
(given as `x_i = d_{p+2i}`) into a backward solution of the continued-fraction recurrence. -/
theorem backward_of_threeTerm {α β γ : ℕ → ℝ} {lam : ℝ} {p : ℕ} (hγ : ∀ j, 2 ≤ j → γ j ≠ 0)
    {x : ℕ → ℝ} (hx : ∀ i, α (p + 2 * i + 2) * x (i + 2) +
      (β (p + 2 * i + 2) - lam) * x (i + 1) + γ (p + 2 * i + 2) * x i = 0) (k : ℕ) :
    let T : ℕ → ℝ := fun i => ∏ l ∈ Finset.range i, -(γ (p + 2 * l + 2))⁻¹
    ((x k * T k : ℝ) : ℂ) = ((β (p + 2 * k + 2) - lam : ℝ) : ℂ) *
        ((x (k + 1) * T (k + 1) : ℝ) : ℂ) +
      ((if k + 1 = 0 then 1 else -1) * (α (p + 2 * (k + 1)) * γ (p + 2 * (k + 1) + 2)) : ℂ) *
        ((x (k + 2) * T (k + 2) : ℝ) : ℂ) := by
  intro T
  have hTs : ∀ i, T (i + 1) = T i * -(γ (p + 2 * i + 2))⁻¹ := fun i =>
    Finset.prod_range_succ _ _
  have hi1 := mul_inv_cancel₀ (hγ (p + 2 * k + 2) (by omega))
  have hi2 := mul_inv_cancel₀ (hγ (p + 2 * k + 4) (by omega))
  have h := hx k
  rw [ite_eq_right_iff.2 (fun h => absurd h (Nat.succ_ne_zero k)),
    show p + 2 * (k + 1) = p + 2 * k + 2 by ring, show p + 2 * k + 2 + 2 = p + 2 * k + 4 by ring,
    hTs (k + 1), hTs k, show p + 2 * (k + 1) + 2 = p + 2 * k + 4 by ring]
  push_cast
  have e : (x k * T k : ℂ) = (β (p + 2 * k + 2) - lam) *
      (x (k + 1) * (T k * -(γ (p + 2 * k + 2))⁻¹))
      + -1 * (α (p + 2 * k + 2) * γ (p + 2 * k + 4)) *
        (x (k + 2) * (T k * -(γ (p + 2 * k + 2))⁻¹ * -(γ (p + 2 * k + 4))⁻¹)) := by
    exact_mod_cast (by
      linear_combination (T k * (γ (p + 2 * k + 2))⁻¹) * h - x k * T k * hi1 +
        α (p + 2 * k + 2) * x (k + 2) * T k * (γ (p + 2 * k + 2))⁻¹ * hi2 :
      x k * T k = (β (p + 2 * k + 2) - lam) * (x (k + 1) * (T k * -(γ (p + 2 * k + 2))⁻¹))
      + -1 * (α (p + 2 * k + 2) * γ (p + 2 * k + 4)) *
        (x (k + 2) * (T k * -(γ (p + 2 * k + 2))⁻¹ * -(γ (p + 2 * k + 4))⁻¹)))
  rw [e]
  push_cast
  ring


/-- **The right side of 30.3.5 determines the minimal solution** (Pincherle): if the continued
fraction `α_pγ_{p+2}/(β_{p+2} - λ - α_{p+2}γ_{p+4}/(⋯))` converges to `v` and `u, e` is a
fundamental pair of `α_j d_{j+2} + (β_j - λ) d_j + γ_j d_{j-2} = 0` along `j = p + 2i` with
`u_i/e_i → 0`, then `u₀ ≠ 0` and `v = -α_p u₁/u₀`. -/
theorem eq_of_hasContinuedFraction_right {α β γ : ℕ → ℝ} {lam : ℝ} {p : ℕ}
    (hα : ∀ j, α j ≠ 0) (hγ : ∀ j, 2 ≤ j → γ j ≠ 0) {u e : ℕ → ℝ}
    (hu : ∀ i, α (p + 2 * i + 2) * u (i + 2) +
      (β (p + 2 * i + 2) - lam) * u (i + 1) + γ (p + 2 * i + 2) * u i = 0)
    (he : ∀ i, α (p + 2 * i + 2) * e (i + 2) +
      (β (p + 2 * i + 2) - lam) * e (i + 1) + γ (p + 2 * i + 2) * e i = 0)
    (hW : u 0 * e 1 - u 1 * e 0 ≠ 0) (huev : ∀ᶠ i in atTop, u i ≠ 0)
    (heev : ∀ᶠ i in atTop, e i ≠ 0) (hue : Tendsto (fun i => u i / e i) atTop (𝓝 0)) {v : ℂ}
    (hv : DLMF.Core.HasContinuedFraction
      (fun i => ((if i = 0 then 1 else -1) * (α (p + 2 * i) * γ (p + 2 * i + 2)) : ℂ))
      (fun i => ((β (p + 2 * i + 2) - lam : ℝ) : ℂ)) v) :
    u 0 ≠ 0 ∧ v = ((-(α p * u 1 / u 0) : ℝ) : ℂ) := by
  set T : ℕ → ℝ := fun i => ∏ l ∈ Finset.range i, -(γ (p + 2 * l + 2))⁻¹
  have hTne : ∀ i, T i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun l _ => neg_ne_zero.2 (inv_ne_zero (hγ _ (by omega)))
  set a : ℕ → ℂ := fun i => (if i = 0 then 1 else -1) * (α (p + 2 * i) * γ (p + 2 * i + 2) : ℂ)
  set b : ℕ → ℂ := fun i => ((β (p + 2 * i + 2) - lam : ℝ) : ℂ)
  set U : ℕ → ℂ := fun i => ((u i * T i : ℝ) : ℂ)
  set E : ℕ → ℂ := fun i => ((e i * T i : ℝ) : ℂ)
  have ha : ∀ i, a i ≠ 0 := fun i => by
    refine mul_ne_zero (by split_ifs <;> norm_num) (mul_ne_zero ?_ ?_) <;> norm_cast
    · exact hα _
    · exact hγ _ (by omega)
  have hU : ∀ k, U k = b k * U (k + 1) + a (k + 1) * U (k + 2) := backward_of_threeTerm hγ hu
  have hE : ∀ k, E k = b k * E (k + 1) + a (k + 1) * E (k + 2) := backward_of_threeTerm hγ he
  have hW' : ∀ k, U k * E (k + 1) - U (k + 1) * E k ≠ 0 := by
    intro k
    induction k with
    | zero =>
      simp only [U, E]
      have : u 0 * T 0 * (e 1 * T 1) - u 1 * T 1 * (e 0 * T 0) =
          T 0 * T 1 * (u 0 * e 1 - u 1 * e 0) := by
        ring
      exact_mod_cast this ▸ mul_ne_zero (mul_ne_zero (hTne 0) (hTne 1)) hW
    | succ k ih =>
      intro h
      exact ih (by rw [casoratian_backward hU hE k, h, mul_zero])
  have hUev : ∀ᶠ i in atTop, U i ≠ 0 := huev.mono fun i hi => by
    simp only [U]; exact_mod_cast mul_ne_zero hi (hTne i)
  have hEev : ∀ᶠ i in atTop, E i ≠ 0 := heev.mono fun i hi => by
    simp only [E]; exact_mod_cast mul_ne_zero hi (hTne i)
  have hUE : Tendsto (fun i => U i / E i) atTop (𝓝 0) := by
    have : Tendsto (fun i => ((u i / e i : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp hue
    refine this.congr fun i => ?_
    simp only [U, E]
    push_cast
    rw [mul_div_mul_right _ _ (by exact_mod_cast hTne i)]
  obtain ⟨h0, hv'⟩ := eq_of_hasContinuedFraction_of_minimal ha hU hE hW' hUev hEev hUE hv
  have hu0 : u 0 ≠ 0 := fun h => h0 (by simp [U, h])
  refine ⟨hu0, ?_⟩
  rw [hv']
  have hT1 : T 1 = -(γ (p + 2))⁻¹ := by simp [T]
  have hT0 : T 0 = 1 := by simp [T]
  have hg := hγ (p + 2) (by omega)
  simp only [U, a, ↓reduceIte, one_mul, hT1, hT0, mul_zero, add_zero, mul_one]
  have hg' : (γ (p + 2) : ℂ) ≠ 0 := by exact_mod_cast hg
  push_cast
  field_simp


/-! ### The left side of 30.3.5 -/

/-- The pairs `(x_k, x_{k+1})` of the two-step recursion `x_{k+2} = F_k(x_k, x_{k+1})` with
initial values `x₀, x₁`. -/
def twoStepPair (x₀ x₁ : ℂ) (F : ℕ → ℂ → ℂ → ℂ) : ℕ → ℂ × ℂ
  | 0 => (x₀, x₁)
  | n + 1 => ((twoStepPair x₀ x₁ F n).2,
      F n (twoStepPair x₀ x₁ F n).1 (twoStepPair x₀ x₁ F n).2)

/-- The two-step recursion `x_{k+2} = F_k(x_k, x_{k+1})`. -/
def twoStep (x₀ x₁ : ℂ) (F : ℕ → ℂ → ℂ → ℂ) (n : ℕ) : ℂ := (twoStepPair x₀ x₁ F n).1

/-- The initial value `x₀`. -/
theorem twoStep_zero (x₀ x₁ : ℂ) (F : ℕ → ℂ → ℂ → ℂ) : twoStep x₀ x₁ F 0 = x₀ := by
  simp [twoStep, twoStepPair]

/-- The initial value `x₁`. -/
theorem twoStep_one (x₀ x₁ : ℂ) (F : ℕ → ℂ → ℂ → ℂ) : twoStep x₀ x₁ F 1 = x₁ := by
  simp [twoStep, twoStepPair]

/-- The recursion `x_{k+2} = F_k(x_k, x_{k+1})`. -/
theorem twoStep_add_two (x₀ x₁ : ℂ) (F : ℕ → ℂ → ℂ → ℂ) (n : ℕ) :
    twoStep x₀ x₁ F (n + 2) = F n (twoStep x₀ x₁ F n) (twoStep x₀ x₁ F (n + 1)) := by
  simp [twoStep, twoStepPair]


/-- The interior step of `exists_solution_of_cf_equation`: the backward recurrence of the
left continued fraction, rescaled by `S`, is the recurrence 30.3.5 read upwards. -/
theorem left_interior {α β γ : ℕ → ℝ} {lam : ℝ} {p j : ℕ} {w S : ℕ → ℂ}
    (hSs : ∀ i, S (i + 1) = S i * -((α (p - 2 - 2 * i) : ℂ))⁻¹) (hSne : ∀ i, S i ≠ 0) {k : ℕ}
    (e1 : p - 2 - 2 * k = j + 2) (e2 : p - 2 - 2 * (k + 1) = j) (e3 : p - 2 * (k + 1) = j + 2)
    (h : w k = ((β (p - 2 - 2 * k) - lam : ℝ) : ℂ) * w (k + 1) +
      (if k + 1 = 0 then 1 else -1) * (α (p - 2 - 2 * (k + 1)) * γ (p - 2 * (k + 1)) : ℂ) *
        w (k + 2)) :
    (α (j + 2) : ℂ) * (w k / S k) + ((β (j + 2) - lam : ℝ) : ℂ) * (w (k + 1) / S (k + 1)) +
      (γ (j + 2) : ℂ) * (w (k + 2) / S (k + 2)) = 0 := by
  rw [hSs (k + 1), hSs k]
  simp only [ite_eq_right_iff.2 (fun h => absurd h (Nat.succ_ne_zero k))] at h
  rw [e1, e2, e3] at h
  rw [e1, e2]
  have h3 := hSne k
  field_simp
  linear_combination (α (j + 2) : ℂ) * h

/-- The junction step of `exists_solution_of_cf_equation`, at `j = p`. -/
theorem left_junction {α β γ : ℕ → ℝ} {lam : ℝ} {p : ℕ} (hα2 : (α (p - 2) : ℂ) ≠ 0)
    (hg : (γ p : ℂ) ≠ 0) {u : ℕ → ℂ} (hu0 : u 0 ≠ 0) {tail : ℂ}
    (heq : ((β p - lam : ℝ) : ℂ) - tail = -(α p : ℂ) * u 1 / u 0) :
    (α p : ℂ) * u 1 + ((β p - lam : ℝ) : ℂ) * u 0 +
      (γ p : ℂ) * (tail * u 0 / ((α (p - 2) : ℂ) * γ p) / (1 * -((α (p - 2) : ℂ))⁻¹)) = 0 := by
  have ht2 : tail = ((β p - lam : ℝ) : ℂ) + (α p : ℂ) * u 1 / u 0 := by
    linear_combination -heq
  rw [ht2]
  field_simp
  ring

/-- **A solution of the whole recurrence from 30.3.5**: if `u` solves
`α_j d_{j+2} + (β_j - λ) d_j + γ_j d_{j-2} = 0` along `j = p + 2i` (`i ≥ 1`), `u₀ ≠ 0`, the finite
continuant on the left of 30.3.5 is nonzero and the left side of 30.3.5 equals `-α_p u₁/u₀`,
then `u` extends downwards to a solution `F_s = d_{p mod 2 + 2s}` of the recurrence for all
`s`, including the bottom equation at `j = p mod 2`. -/
theorem exists_solution_of_cf_equation {α β γ : ℕ → ℝ} {lam : ℝ} {p : ℕ}
    (hα : ∀ j, α j ≠ 0) (hγ : ∀ j, 2 ≤ j → γ j ≠ 0) {u : ℕ → ℂ}
    (hu : ∀ i, (α (p + 2 * i + 2) : ℂ) * u (i + 2) + ((β (p + 2 * i + 2) - lam : ℝ) : ℂ) * u (i + 1)
      + (γ (p + 2 * i + 2) : ℂ) * u i = 0) (hu0 : u 0 ≠ 0)
    (hcont : (DLMF.Core.continuedFractionContinuants
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2)).2.1 ≠ 0)
    (heq : ((β p - lam : ℝ) : ℂ) - DLMF.Core.continuedFractionTail
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2) = -(α p : ℂ) * u 1 / u 0) :
    ∃ F : ℕ → ℂ, (∀ i, F (p / 2 + i) = u i) ∧
      (∀ s, (α (p % 2 + 2 * s + 2) : ℂ) * F (s + 2) +
        ((β (p % 2 + 2 * s + 2) - lam : ℝ) : ℂ) * F (s + 1) +
        (γ (p % 2 + 2 * s + 2) : ℂ) * F s = 0) ∧
      (α (p % 2) : ℂ) * F 1 + ((β (p % 2) - lam : ℝ) : ℂ) * F 0 = 0 := by
  set N := p / 2
  set q := p % 2
  set aL : ℕ → ℂ := fun i => (if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i) : ℂ)
  set bL : ℕ → ℂ := fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)
  set tail := DLMF.Core.continuedFractionTail aL bL 0 N
  have hαc : ∀ j, (α j : ℂ) ≠ 0 := fun j => by exact_mod_cast hα j
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · refine ⟨u, fun i => by rw [hN0, zero_add], fun s => ?_, ?_⟩
    · have h := hu s
      rwa [show p + 2 * s + 2 = q + 2 * s + 2 by omega] at h
    · have ht : tail = 0 := by
        simp only [tail, hN0, DLMF.Core.continuedFractionTail,
          DLMF.Core.continuedFractionContinuants_zero, zero_div]
      rw [ht, sub_zero, show p = q by omega] at heq
      field_simp at heq
      linear_combination heq
  have haL : ∀ k, k < N → aL k ≠ 0 := fun k hk => by
    refine mul_ne_zero (by split_ifs <;> norm_num) (mul_ne_zero (hαc _) ?_)
    exact_mod_cast hγ _ (by omega)
  have hcf := DLMF.Legendre.ContinuedFraction.continuants_eq (b := bL) (K := N)
    (fun k _ hk => haL k hk) N le_rfl
  rw [hcf] at hcont
  set S : ℕ → ℂ := fun i => ∏ l ∈ Finset.range i, -((α (p - 2 - 2 * l) : ℂ))⁻¹
  have hSs : ∀ i, S (i + 1) = S i * -((α (p - 2 - 2 * i) : ℂ))⁻¹ := fun i =>
    Finset.prod_range_succ _ _
  have hSne : ∀ i, S i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun l _ => neg_ne_zero.2 (inv_ne_zero (hαc _))
  have hS0 : S 0 = 1 := by simp [S]
  set w : ℕ → ℂ := twoStep (u 0) (tail * u 0 / aL 0) (fun k x y => (x - bL k * y) / aL (k + 1))
  have hw0 : w 0 = u 0 := twoStep_zero _ _ _
  have hw1 : w 1 = tail * u 0 / aL 0 := twoStep_one _ _ _
  have hw : ∀ k, k + 2 ≤ N → w k = bL k * w (k + 1) + aL (k + 1) * w (k + 2) := by
    intro k hk
    have h := twoStep_add_two (u 0) (tail * u 0 / aL 0) (fun k x y => (x - bL k * y) / aL (k + 1)) k
    change w (k + 2) = (w k - bL k * w (k + 1)) / aL (k + 1) at h
    rw [h, mul_div_cancel₀ _ (haL (k + 1) (by omega))]
    ring
  have hval : (GenContFract.ofFun 0 aL bL).nums N / (GenContFract.ofFun 0 aL bL).dens N =
      aL 0 * w 1 / w 0 := by
    rw [hw1, hw0, mul_div_assoc', mul_div_cancel_left₀ _ (haL 0 hNpos), mul_div_cancel_right₀ _ hu0]
    simp only [tail, DLMF.Core.continuedFractionTail, hcf]
  have hb := bottom_of_convs_eq hNpos haL hw hcont (by rwa [hw0]) hval
  set F : ℕ → ℂ := fun s => if N ≤ s then u (s - N) else w (N - s) / S (N - s)
  have hFl : ∀ s, s ≤ N → F s = w (N - s) / S (N - s) := by
    intro s hs
    by_cases h : N ≤ s
    · have : s = N := le_antisymm hs h
      simp only [F, this, le_refl, ↓reduceIte, Nat.sub_self, hw0, hS0, div_one]
    · simp only [F, h, ↓reduceIte]
  have hFr : ∀ i, F (N + i) = u i := fun i => by
    simp only [F, show N ≤ N + i by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  refine ⟨F, hFr, fun t => ?_, ?_⟩
  · rcases Nat.lt_or_ge t (N - 1) with ht | ht
    · -- interior: `k = N - t - 2`
      obtain ⟨k, hk⟩ : ∃ k, N = t + k + 2 := ⟨N - t - 2, by omega⟩
      rw [hFl t (by omega), hFl (t + 1) (by omega), hFl (t + 2) (by omega),
        show N - t = k + 2 by omega, show N - (t + 1) = k + 1 by omega,
        show N - (t + 2) = k by omega]
      exact left_interior hSs hSne (show p - 2 - 2 * k = q + 2 * t + 2 by omega)
        (show p - 2 - 2 * (k + 1) = q + 2 * t by omega)
        (show p - 2 * (k + 1) = q + 2 * t + 2 by omega) (hw k (by omega))
    · rcases Nat.eq_or_lt_of_le ht with ht' | ht'
      · -- junction `j = p`
        rw [hFl t (by omega), show N - t = 1 by omega, show t + 1 = N + 0 by omega, hFr,
          show t + 2 = N + 1 by omega, hFr, hSs 0, hS0, hw1]
        rw [show q + 2 * t + 2 = p by omega]
        have ha0 : aL 0 = (α (p - 2) : ℂ) * γ p := by
          simp only [aL, ↓reduceIte, one_mul, show p - 2 * 0 = p by omega,
            show p - 2 - 2 * 0 = p - 2 by omega]
        rw [ha0, show p - 2 - 2 * 0 = p - 2 by omega]
        exact left_junction (hαc (p - 2)) (by exact_mod_cast hγ p (by omega)) hu0 heq
      · -- right part
        have h := hu (t - N)
        have e2 : F (t + 2) = u (t - N + 2) := by rw [show t + 2 = N + (t - N + 2) by omega, hFr]
        have e1 : F (t + 1) = u (t - N + 1) := by rw [show t + 1 = N + (t - N + 1) by omega, hFr]
        have e0 : F t = u (t - N) := by
          have := hFr (t - N); rwa [show N + (t - N) = t by omega] at this
        rw [e2, e1, e0, show q + 2 * t + 2 = p + 2 * (t - N) + 2 by omega]
        exact h
  · -- bottom
    rw [hFl 0 (by omega), hFl 1 (by omega), Nat.sub_zero,
      show N = N - 1 + 1 by omega, hSs (N - 1), show N - 1 + 1 - 1 = N - 1 by omega,
      show N - 1 + 1 = N by omega]
    simp only [bL] at hb
    rw [show p - 2 - 2 * (N - 1) = q by omega] at hb ⊢
    have h3 := hSne (N - 1)
    field_simp
    linear_combination (α q : ℂ) * hb


/-! ### Power series solutions of the factor equation -/

/-- A power series with infinite radius whose coefficients satisfy the recurrence 30.4.5 (in the
form `odeSeriesCoeff … = 0`) is an entire solution of the factor equation. -/
theorem isSpheroidalFactor_ofScalars_sum {m : ℕ} {γ2 lam : ℝ} {c : ℕ → ℂ}
    (hr : (FormalMultilinearSeries.ofScalars ℂ c).radius = ⊤)
    (hc : ∀ n, odeSeriesCoeff 1 0 (-1) 0 (-2 * ((m : ℂ) + 1)) 0
      ((lam : ℂ) - m * ((m : ℂ) + 1) + γ2) 0 (-(γ2 : ℂ)) c n = 0) :
    IsSpheroidalFactor m γ2 lam (FormalMultilinearSeries.ofScalars ℂ c).sum := by
  have h : HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalars ℂ c).sum
      (FormalMultilinearSeries.ofScalars ℂ c) 0 ⊤ := by
    have := (FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall (by rw [hr]; simp)
    rwa [hr] at this
  refine ⟨fun z => (h.differentiableOn z (by simp)).differentiableAt
    (Metric.isOpen_eball.mem_nhds (by simp)), fun z => ?_⟩
  have hs := hasSum_secondOrderOperator_coeff_mul_pow (a0 := 1) (a1 := 0) (a2 := -1) (b0 := 0)
    (b1 := -2 * ((m : ℂ) + 1)) (b2 := 0) (c0 := (lam : ℂ) - m * ((m : ℂ) + 1) + γ2) (c1 := 0)
    (c2 := -(γ2 : ℂ)) h (z := z) (by simp)
  simp only [hc, zero_mul] at hs
  have := hs.unique hasSum_zero
  linear_combination this


/-! ### The power-series case (coefficients 30.3.6) -/

/-- The limits `(β_J - λ)/α_J → -1` and `γ_J/α_J → 0` (coefficients 30.3.6) along
`J = p + 2t + 2`. -/
theorem tendsto_spheroidalPower_ratio_limits (m : ℕ) (γ2 lam : ℝ) (p : ℕ) :
    Tendsto (fun t => (spheroidalPowerBeta m γ2 (p + 2 * t + 2) - lam) /
        spheroidalPowerAlpha m γ2 (p + 2 * t + 2)) atTop (𝓝 (-1)) ∧
      Tendsto (fun t => γ2 / spheroidalPowerAlpha m γ2 (p + 2 * t + 2)) atTop (𝓝 0) := by
  set J : ℕ → ℕ := fun t => p + 2 * t + 2
  have hJ : Tendsto J atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun t ht => by simp only [J]; omega⟩
  have hJr : Tendsto (fun t => ((J t : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hJ
  have i1 : Tendsto (fun t => 1 / ((J t : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hJ
  have i2 : Tendsto (fun t => 1 / ((J t : ℝ) + 2)) atTop (𝓝 0) := by
    refine ((tendsto_atTop_add_const_right _ 2 hJr).inv_tendsto_atTop).congr fun t => ?_
    simp [one_div]
  have i3 : Tendsto (fun t => (J t : ℝ) / ((J t : ℝ) + 1)) atTop (𝓝 1) :=
    (tendsto_natCast_div_add_atTop (1 : ℝ)).comp hJ
  have hDA : Tendsto (fun t => (spheroidalPowerBeta m γ2 (J t) - lam) /
      spheroidalPowerAlpha m γ2 (J t)) atTop (𝓝 (-1)) := by
    have e : ∀ t, (spheroidalPowerBeta m γ2 (J t) - lam) / spheroidalPowerAlpha m γ2 (J t) =
        -1 - ((2 * (m : ℝ) - 2) * ((J t : ℝ) / ((J t : ℝ) + 1)) * (1 / ((J t : ℝ) + 2)) +
          ((m : ℝ) ^ 2 + m - 2 - γ2 - lam) * (1 / ((J t : ℝ) + 1)) * (1 / ((J t : ℝ) + 2))) := by
      intro t
      simp only [spheroidalPowerBeta, spheroidalPowerAlpha]
      field_simp
      ring
    simp only [e]
    simpa using ((((i3.const_mul _).mul i2).add ((i1.const_mul _).mul i2)).const_sub (-1))
  have hCA : Tendsto (fun t => γ2 / spheroidalPowerAlpha m γ2 (J t)) atTop (𝓝 0) := by
    have e : ∀ t, γ2 / spheroidalPowerAlpha m γ2 (J t) =
        -γ2 * (1 / ((J t : ℝ) + 1)) * (1 / ((J t : ℝ) + 2)) := by
      intro t
      simp only [spheroidalPowerAlpha]
      field_simp
    simp only [e]
    simpa using (i1.const_mul (-γ2)).mul i2
  exact ⟨hDA, hCA⟩

/-- **A fundamental pair for the recurrence 30.4.5** along `j = p + 2t` (Poincaré–Perron): a
minimal solution `u` with `u_{t+1}/u_t → 0` and a dominant solution `e` with `u_t/e_t → 0`. -/
theorem exists_spheroidalPower_fundamentalPair (m : ℕ) {γ2 : ℝ} (hγ : γ2 ≠ 0) (lam : ℝ)
    (p : ℕ) :
    ∃ u e : ℕ → ℝ,
      (∀ t, spheroidalPowerAlpha m γ2 (p + 2 * t + 2) * u (t + 2) +
        (spheroidalPowerBeta m γ2 (p + 2 * t + 2) - lam) * u (t + 1) +
        spheroidalPowerGamma m γ2 (p + 2 * t + 2) * u t = 0) ∧
      (∀ t, spheroidalPowerAlpha m γ2 (p + 2 * t + 2) * e (t + 2) +
        (spheroidalPowerBeta m γ2 (p + 2 * t + 2) - lam) * e (t + 1) +
        spheroidalPowerGamma m γ2 (p + 2 * t + 2) * e t = 0) ∧
      u 0 * e 1 - u 1 * e 0 ≠ 0 ∧ (∀ᶠ t in atTop, u t ≠ 0) ∧ (∀ᶠ t in atTop, e t ≠ 0) ∧
      Tendsto (fun t => u t / e t) atTop (𝓝 0) ∧
      Tendsto (fun t => u (t + 1) / u t) atTop (𝓝 0) := by
  obtain ⟨hD, hC⟩ := tendsto_spheroidalPower_ratio_limits m γ2 lam p
  have hA : ∀ t, spheroidalPowerAlpha m γ2 (p + 2 * t + 2) ≠ 0 := fun t => by
    simp only [spheroidalPowerAlpha]
    exact mul_ne_zero (neg_ne_zero.2 (by positivity)) (by positivity)
  obtain ⟨u, e, hu, he, hW, hev, hu1, -, hue⟩ :=
    exists_fundamental_pair_of_recurrence (𝕜 := ℝ) (ρ₁ := 0) (ρ₂ := 1) (by norm_num)
      (by simpa using hD) (by simpa using hC)
      (fun t => div_ne_zero hγ (hA t))
  refine ⟨u, e, fun t => ?_, fun t => ?_, hW, hev.mono fun t h => h.1, hev.mono fun t h => h.2,
    hue, hu1⟩
  · have h := hu t
    have hAt := hA t
    simp only [spheroidalPowerGamma]
    field_simp at h
    linear_combination h
  · have h := he t
    have hAt := hA t
    simp only [spheroidalPowerGamma]
    field_simp at h
    linear_combination h


/-- `‖F_s‖ R^s → 0` for every `R > 0` when `F_{N+i+1}/F_{N+i} → 0` (ratio test). -/
theorem tendsto_norm_mul_pow_of_ratio {F : ℕ → ℂ} {N : ℕ}
    (hF : Tendsto (fun i => F (N + i + 1) / F (N + i)) atTop (𝓝 0))
    (hev : ∀ᶠ i in atTop, F (N + i) ≠ 0) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0) := by
  set f : ℕ → ℂ := fun i => F (N + i) * (R : ℂ) ^ i
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hratio : Tendsto (fun i => ‖f (i + 1)‖ / ‖f i‖) atTop (𝓝 0) := by
    have := (hF.norm.mul_const R)
    rw [norm_zero, zero_mul] at this
    refine this.congr' ?_
    filter_upwards [hev] with i hi
    have hn : ‖F (N + i)‖ ≠ 0 := norm_ne_zero_iff.2 hi
    simp only [f, norm_mul, norm_pow, norm_div, show N + (i + 1) = N + i + 1 by ring, pow_succ,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    field_simp
  have hs : Summable f := summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
    (hev.mono fun i hi => mul_ne_zero hi (pow_ne_zero _ hR')) hratio
  have h0 := hs.tendsto_atTop_zero.norm.mul_const (R ^ N)
  rw [norm_zero, zero_mul] at h0
  rw [← tendsto_add_atTop_iff_nat N]
  refine h0.congr fun i => ?_
  simp only [f, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    add_comm i N, pow_add]
  ring


/-- A power series supported on one parity class, `c_k = F_{k/2}` for `k ≡ q (mod 2)`, with
`‖F_s‖ Rˢ → 0` for every `R > 0`, has infinite radius of convergence. -/
theorem radius_ofScalars_parity_eq_top {F : ℕ → ℂ} (q : ℕ)
    (hF : ∀ R : ℝ, 0 < R → Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0)) :
    (FormalMultilinearSeries.ofScalars ℂ
      (fun k => if k % 2 = q then F (k / 2) else 0)).radius = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  set R1 : ℝ := max (r : ℝ) 1
  have hR1 : 1 ≤ R1 := le_max_right _ _
  have hG := (hF (R1 ^ 2) (by positivity)).comp
    (Nat.tendsto_div_const_atTop (n := 2) two_ne_zero)
  have hG' := hG.const_mul R1
  rw [mul_zero] at hG'
  refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0)
    (squeeze_zero (fun n => by positivity) (fun n => ?_) hG')
  rw [FormalMultilinearSeries.ofScalars_norm]
  simp only [Function.comp_apply]
  have hr : (r : ℝ) ^ n ≤ R1 * (R1 ^ 2) ^ (n / 2) := by
    calc (r : ℝ) ^ n ≤ R1 ^ n := pow_le_pow_left₀ r.2 (le_max_left _ _) n
      _ ≤ R1 ^ (2 * (n / 2) + 1) := pow_le_pow_right₀ hR1 (by omega)
      _ = R1 * (R1 ^ 2) ^ (n / 2) := by rw [pow_succ, pow_mul]; ring
  split_ifs
  · calc ‖F (n / 2)‖ * (r : ℝ) ^ n ≤ ‖F (n / 2)‖ * (R1 * (R1 ^ 2) ^ (n / 2)) := by gcongr
      _ = R1 * (‖F (n / 2)‖ * (R1 ^ 2) ^ (n / 2)) := by ring
  · simp only [norm_zero, zero_mul]; positivity


/-- `coeffShift (coeffShift c) n = c (n - 2)` for `n ≥ 2` and `0` otherwise. -/
theorem coeffShift_coeffShift (c : ℕ → ℂ) (n : ℕ) :
    coeffShift (coeffShift c) n = if 2 ≤ n then c (n - 2) else 0 := by
  rcases n with _ | _ | n <;> simp [coeffShift]

/-- A sequence that agrees from `N` on with a real minimal solution `u` (`u_{i+1}/u_i → 0`,
`u_i ≠ 0` eventually, `u_0 ≠ 0`) decays faster than every geometric sequence and is nonzero. -/
theorem decay_of_minimal {F : ℕ → ℂ} {u : ℕ → ℝ} {N : ℕ} (hFr : ∀ i, F (N + i) = u i)
    (hu1 : Tendsto (fun t => u (t + 1) / u t) atTop (𝓝 0)) (huev : ∀ᶠ t in atTop, u t ≠ 0)
    (hu0 : u 0 ≠ 0) :
    (∀ R : ℝ, 0 < R → Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0)) ∧ F ≠ 0 := by
  have hratio : Tendsto (fun i => F (N + i + 1) / F (N + i)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp hu1
    rw [Complex.ofReal_zero] at this
    refine this.congr fun i => ?_
    simp only [Function.comp_apply, hFr, show N + i + 1 = N + (i + 1) by ring]
    push_cast; rfl
  have hev : ∀ᶠ i in atTop, F (N + i) ≠ 0 := huev.mono fun i hi => by
    rw [hFr]; exact_mod_cast hi
  refine ⟨fun R hR => tendsto_norm_mul_pow_of_ratio hratio hev hR, fun h => hu0 ?_⟩
  have := congrFun h (N + 0)
  rw [hFr, Pi.zero_apply] at this
  exact_mod_cast this

/-- The coefficients `c_k = F_{k/2}` (`k ≡ q mod 2`) satisfy the recurrence 30.4.5 when `F`
solves the recurrence with the coefficients 30.3.6, including the bottom equation. -/
theorem odeSeriesCoeff_parity_eq_zero (m : ℕ) (γ2 lam : ℝ) {q : ℕ} (hq : q < 2) {F : ℕ → ℂ}
    (hrec : ∀ s, (spheroidalPowerAlpha m γ2 (q + 2 * s + 2) : ℂ) * F (s + 2) +
      ((spheroidalPowerBeta m γ2 (q + 2 * s + 2) - lam : ℝ) : ℂ) * F (s + 1) +
      (spheroidalPowerGamma m γ2 (q + 2 * s + 2) : ℂ) * F s = 0)
    (hbot : (spheroidalPowerAlpha m γ2 q : ℂ) * F 1 +
      ((spheroidalPowerBeta m γ2 q - lam : ℝ) : ℂ) * F 0 = 0) (n : ℕ) :
    odeSeriesCoeff 1 0 (-1) 0 (-2 * ((m : ℂ) + 1)) 0 ((lam : ℂ) - m * ((m : ℂ) + 1) + γ2) 0
      (-(γ2 : ℂ)) (fun k => if k % 2 = q then F (k / 2) else 0) n = 0 := by
  set c : ℕ → ℂ := fun k => if k % 2 = q then F (k / 2) else 0
  rw [odeSeriesCoeff_def, coeffShift_coeffShift]
  by_cases hn : n % 2 = q
  · obtain ⟨s, rfl⟩ : ∃ s, n = q + 2 * s := ⟨n / 2, by omega⟩
    have e0 : c (q + 2 * s) = F s := by
      simp only [c, show (q + 2 * s) % 2 = q by omega, ↓reduceIte,
        show (q + 2 * s) / 2 = s by omega]
    have e2 : c (q + 2 * s + 2) = F (s + 1) := by
      simp only [c, show (q + 2 * s + 2) % 2 = q by omega, ↓reduceIte,
        show (q + 2 * s + 2) / 2 = s + 1 by omega]
    rw [e0, e2]
    rcases s with _ | t
    · have h := hbot
      simp only [spheroidalPowerAlpha, spheroidalPowerBeta] at h
      simp only [show ¬ 2 ≤ q + 2 * 0 by omega, ↓reduceIte]
      push_cast at h ⊢
      linear_combination -h
    · have e4 : c (q + 2 * (t + 1) - 2) = F t := by
        simp only [c, show (q + 2 * (t + 1) - 2) % 2 = q by omega, ↓reduceIte,
          show (q + 2 * (t + 1) - 2) / 2 = t by omega]
      simp only [show 2 ≤ q + 2 * (t + 1) by omega, ↓reduceIte, e4]
      have h := hrec t
      simp only [spheroidalPowerAlpha, spheroidalPowerBeta, spheroidalPowerGamma] at h
      push_cast at h ⊢
      linear_combination -h
  · have z0 : c n = 0 := by simp only [c, hn, ↓reduceIte]
    have z2 : c (n + 2) = 0 := by simp only [c, show ¬ (n + 2) % 2 = q by omega, ↓reduceIte]
    have z4 : (if 2 ≤ n then c (n - 2) else 0) = 0 := by
      split_ifs with h2
      · simp only [c, show ¬ (n - 2) % 2 = q by omega, ↓reduceIte]
      · rfl
    rw [z0, z2, z4]
    simp

/-- **The power-series step** (DLMF §30.3(ii)): a solution `F` of the three-term recurrence
with the coefficients 30.3.6 on the parity class `q < 2`, including the bottom equation,
decaying faster than every geometric sequence and not identically zero, gives the nonzero entire
factor `g(z) = ∑ₛ Fₛ z^{q+2s}` of parity `q`. -/
theorem exists_factor_of_power_coeffs (m : ℕ) (γ2 lam : ℝ) {q : ℕ} (hq : q < 2) (F : ℕ → ℂ)
    (hrec : ∀ s, (spheroidalPowerAlpha m γ2 (q + 2 * s + 2) : ℂ) * F (s + 2) +
      ((spheroidalPowerBeta m γ2 (q + 2 * s + 2) - lam : ℝ) : ℂ) * F (s + 1) +
      (spheroidalPowerGamma m γ2 (q + 2 * s + 2) : ℂ) * F s = 0)
    (hbot : (spheroidalPowerAlpha m γ2 q : ℂ) * F 1 +
      ((spheroidalPowerBeta m γ2 q - lam : ℝ) : ℂ) * F 0 = 0)
    (hF : ∀ R : ℝ, 0 < R → Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0)) (hne : F ≠ 0) :
    ∃ g : ℂ → ℂ, IsSpheroidalFactor m γ2 lam g ∧ g ≠ 0 ∧ (q = 1 → g 0 = 0) ∧
      (q = 0 → deriv g 0 = 0) := by
  set c : ℕ → ℂ := fun k => if k % 2 = q then F (k / 2) else 0
  have hr := radius_ofScalars_parity_eq_top q hF
  have hg := isSpheroidalFactor_ofScalars_sum hr
    (odeSeriesCoeff_parity_eq_zero m γ2 lam hq hrec hbot)
  have hps : HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalars ℂ c).sum
      (FormalMultilinearSeries.ofScalars ℂ c) 0 ⊤ := by
    have := (FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall (by rw [hr]; simp)
    rwa [hr] at this
  obtain ⟨s0, hs0⟩ := Function.ne_iff.1 hne
  have hcp : c (q + 2 * s0) = F s0 := by
    simp only [c, show (q + 2 * s0) % 2 = q by omega, ↓reduceIte,
      show (q + 2 * s0) / 2 = s0 by omega]
  refine ⟨_, hg, fun h0 => ?_, fun h1 => ?_, fun h0 => ?_⟩
  · have hz : HasFPowerSeriesAt (fun _ => (0 : ℂ)) (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
      have := hps.hasFPowerSeriesAt
      rw [h0] at this
      exact this
    have := congrFun ((FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).1 hz.eq_zero)
      (q + 2 * s0)
    rw [hcp, Pi.zero_apply] at this
    exact hs0 this
  · have hval0 : (FormalMultilinearSeries.ofScalars ℂ c).sum 0 = c 0 := by
      have := FormalMultilinearSeries.ofScalarsSum_zero (E := ℂ) c
      simpa [FormalMultilinearSeries.ofScalarsSum] using this
    rw [hval0]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · have hder0 : deriv (FormalMultilinearSeries.ofScalars ℂ c).sum 0 = c 1 := by
      rw [hps.hasFPowerSeriesAt.deriv, FormalMultilinearSeries.ofScalars_apply_eq]
      simp
    rw [hder0]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)

/-- **Roots of 30.3.5 are eigenvalues, coefficients 30.3.6**, for `γ² ≠ 0`. -/
theorem spheroidal_eigenvalue_of_cf_power {m : ℕ} {γ2 : ℝ} (hγ : γ2 ≠ 0) (p : ℕ) (lam : ℝ)
    (v : ℂ)
    (hcont : (DLMF.Core.continuedFractionContinuants
        (fun i => ((if i = 0 then 1 else -1) *
          (spheroidalPowerAlpha m γ2 (p - 2 - 2 * i) * spheroidalPowerGamma m γ2 (p - 2 * i)) : ℂ))
        (fun i => ((spheroidalPowerBeta m γ2 (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2)).2.1 ≠ 0)
    (hcf : DLMF.Core.HasContinuedFraction
        (fun i => ((if i = 0 then 1 else -1) *
          (spheroidalPowerAlpha m γ2 (p + 2 * i) * spheroidalPowerGamma m γ2 (p + 2 * i + 2)) : ℂ))
        (fun i => ((spheroidalPowerBeta m γ2 (p + 2 * i + 2) - lam : ℝ) : ℂ)) v)
    (heq : ((spheroidalPowerBeta m γ2 p - lam : ℝ) : ℂ) - DLMF.Core.continuedFractionTail
        (fun i => ((if i = 0 then 1 else -1) *
          (spheroidalPowerAlpha m γ2 (p - 2 - 2 * i) * spheroidalPowerGamma m γ2 (p - 2 * i)) : ℂ))
        (fun i => ((spheroidalPowerBeta m γ2 (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2) = v) :
    ∃ j : ℕ, lam = spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2 := by
  obtain ⟨u, e, hu, he, hW, huev, heev, hue, hu1⟩ :=
    exists_spheroidalPower_fundamentalPair m hγ lam p
  have hα : ∀ j, spheroidalPowerAlpha m γ2 j ≠ 0 := fun j => by
    simp only [spheroidalPowerAlpha]
    exact mul_ne_zero (neg_ne_zero.2 (by positivity)) (by positivity)
  have hγ' : ∀ j, 2 ≤ j → spheroidalPowerGamma m γ2 j ≠ 0 := fun j _ => hγ
  obtain ⟨hu0, hv⟩ := eq_of_hasContinuedFraction_right hα hγ' hu he hW huev heev hue hcf
  obtain ⟨F, hFr, hrec, hbot⟩ := exists_solution_of_cf_equation (u := fun i => (u i : ℂ)) hα hγ'
    (fun i => by exact_mod_cast hu i) (by exact_mod_cast hu0) hcont
    (by rw [heq, hv]; push_cast; ring)
  obtain ⟨hF, hF0⟩ := decay_of_minimal hFr hu1 huev hu0
  obtain ⟨g, hg, hne, h0, h1⟩ :=
    exists_factor_of_power_coeffs m γ2 lam (Nat.mod_lt _ two_pos) F hrec hbot hF hF0
  exact exists_eq_spheroidalEigenvalue_of_factor hg hne (Nat.mod_lt _ two_pos) h0 h1


/-! ### Zero coupling -/

/-- With all partial numerators zero, every convergent is `0`. -/
theorem continuedFractionTail_of_forall_eq_zero {a b : ℕ → ℂ} (ha : ∀ i, a i = 0) (N : ℕ) :
    DLMF.Core.continuedFractionTail a b 0 N = 0 := by
  have h : ∀ n, (DLMF.Core.continuedFractionContinuants a b 0 n).1 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | n
      · rw [DLMF.Core.continuedFractionContinuants_zero]
      · rw [DLMF.Core.continuedFractionContinuants_one, ha 0]
      · rw [DLMF.Core.continuedFractionContinuants_add_two]
        simp only [zero_add, ha (n + 1), or_true, ↓reduceIte]
        exact ih (n + 1) (by omega)
  rw [DLMF.Core.continuedFractionTail_def, h, zero_div]

/-- **Roots of 30.3.5 at `γ² = 0`**: if every `γ_k` vanishes, a root of 30.3.5 is `λ = β_p`. -/
theorem eq_beta_of_cf_of_gamma_eq_zero {α β γ : ℕ → ℝ} {lam : ℝ} {p : ℕ} {v : ℂ}
    (hγ : ∀ k, γ k = 0)
    (hcf : DLMF.Core.HasContinuedFraction
        (fun i => ((if i = 0 then 1 else -1) * (α (p + 2 * i) * γ (p + 2 * i + 2)) : ℂ))
        (fun i => ((β (p + 2 * i + 2) - lam : ℝ) : ℂ)) v)
    (heq : ((β p - lam : ℝ) : ℂ) - DLMF.Core.continuedFractionTail
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2) = v) :
    lam = β p := by
  have hv : v = 0 := tendsto_nhds_unique hcf (tendsto_const_nhds.congr fun N =>
    (continuedFractionTail_of_forall_eq_zero (fun i => by simp [hγ]) N).symm)
  rw [continuedFractionTail_of_forall_eq_zero (fun i => by simp [hγ]), sub_zero, hv] at heq
  have : β p - lam = 0 := by exact_mod_cast heq
  linarith

/-- **Roots of 30.3.5 are eigenvalues, coefficients 30.3.6**, for every real `γ²`. -/
theorem spheroidal_eigenvalue_of_cf_power' {m : ℕ} {γ2 : ℝ} (p : ℕ) (lam : ℝ) (v : ℂ)
    (hcont : (DLMF.Core.continuedFractionContinuants
        (fun i => ((if i = 0 then 1 else -1) *
          (spheroidalPowerAlpha m γ2 (p - 2 - 2 * i) * spheroidalPowerGamma m γ2 (p - 2 * i)) : ℂ))
        (fun i => ((spheroidalPowerBeta m γ2 (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2)).2.1 ≠ 0)
    (hcf : DLMF.Core.HasContinuedFraction
        (fun i => ((if i = 0 then 1 else -1) *
          (spheroidalPowerAlpha m γ2 (p + 2 * i) * spheroidalPowerGamma m γ2 (p + 2 * i + 2)) : ℂ))
        (fun i => ((spheroidalPowerBeta m γ2 (p + 2 * i + 2) - lam : ℝ) : ℂ)) v)
    (heq : ((spheroidalPowerBeta m γ2 p - lam : ℝ) : ℂ) - DLMF.Core.continuedFractionTail
        (fun i => ((if i = 0 then 1 else -1) *
          (spheroidalPowerAlpha m γ2 (p - 2 - 2 * i) * spheroidalPowerGamma m γ2 (p - 2 * i)) : ℂ))
        (fun i => ((spheroidalPowerBeta m γ2 (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2) = v) :
    ∃ j : ℕ, lam = spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2 := by
  rcases eq_or_ne γ2 0 with rfl | hγ
  · refine ⟨p / 2, ?_⟩
    rw [eq_beta_of_cf_of_gamma_eq_zero (fun _ => rfl) hcf heq, show m + p % 2 + 2 * (p / 2) =
      m + p by omega, spheroidalEigenvalue_gamma_zero (by omega), spheroidalPowerBeta]
    push_cast
    ring
  · exact spheroidal_eigenvalue_of_cf_power hγ p lam v hcont hcf heq


/-! ### The Legendre case (coefficients 30.3.7): the fundamental pair -/

/-- `(c + βt)/(t + 2) → β` as `t → ∞`. -/
theorem tendsto_affine_div_natCast_add_two (c β : ℝ) :
    Tendsto (fun t : ℕ => (c + β * t) / ((t : ℝ) + 2)) atTop (𝓝 β) := by
  have h : Tendsto (fun t : ℕ => ((t : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have := (h.const_mul (c - 2 * β)).const_add β
  rw [mul_zero, add_zero] at this
  refine this.congr fun t => ?_
  have : (t : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The limits of the coefficients 30.3.7 along `J = p + 2t + 2`: `α_J → γ²/4`, `γ_J → γ²/4`,
`(β_J - λ)/(t+2)² → 4`. -/
theorem tendsto_spheroidalLegendre_coeffs (m : ℕ) (γ2 lam : ℝ) (p : ℕ) :
    Tendsto (fun t : ℕ => spheroidalLegendreAlpha m γ2 (p + 2 * t + 2)) atTop (𝓝 (γ2 / 4)) ∧
      Tendsto (fun t : ℕ => spheroidalLegendreGamma m γ2 (p + 2 * t + 2)) atTop
        (𝓝 (γ2 / 4)) ∧
      Tendsto (fun t : ℕ => (spheroidalLegendreBeta m γ2 (p + 2 * t + 2) - lam) /
        ((t : ℝ) + 2) ^ 2) atTop (𝓝 4) := by
  have hinv : Tendsto (fun t : ℕ => ((t : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have L := tendsto_affine_div_natCast_add_two
  set c : ℝ := (p : ℝ) + m
  refine ⟨?_, ?_, ?_⟩
  · have := (((L (c + m + 3) 2).mul (L (c + m + 4) 2)).div
      ((L (2 * c + 7) 4).mul (L (2 * c + 9) 4)) (by norm_num)).const_mul γ2
    rw [show γ2 * (2 * 2 / (4 * 4)) = γ2 / 4 by ring] at this
    refine this.congr fun t => ?_
    have : (t : ℝ) + 2 ≠ 0 := by positivity
    simp only [spheroidalLegendreAlpha, c, Pi.div_apply]
    push_cast
    field_simp
    ring
  · have := (((L ((p : ℝ) + 1) 2).mul (L ((p : ℝ) + 2) 2)).div
      ((L (2 * c + 1) 4).mul (L (2 * c + 3) 4)) (by norm_num)).const_mul γ2
    rw [show γ2 * (2 * 2 / (4 * 4)) = γ2 / 4 by ring] at this
    refine this.congr fun t => ?_
    have : (t : ℝ) + 2 ≠ 0 := by positivity
    simp only [spheroidalLegendreGamma, c, Pi.div_apply]
    push_cast
    rw [show 2 * ((p : ℝ) + 2 * t + 2) + 2 * m - 3 = 2 * ((p : ℝ) + m) + 1 + 4 * t by ring,
      show 2 * ((p : ℝ) + 2 * t + 2) + 2 * m - 1 = 2 * ((p : ℝ) + m) + 3 + 4 * t by ring]
    field_simp
    ring
  · have P := (L (c + 2) 2).mul (L (c + 3) 2)
    have I0 := hinv.mul hinv
    have T := (P.add (I0.const_mul ((m : ℝ) ^ 2 - 1))).div
      ((L (2 * c + 3) 4).mul (L (2 * c + 7) 4)) (by norm_num)
    have := (P.sub ((T.const_mul (2 * γ2)).mul I0)).sub (I0.const_mul lam)
    rw [show 2 * 2 - 2 * γ2 * ((2 * 2 + ((m : ℝ) ^ 2 - 1) * (0 * 0)) / (4 * 4)) * (0 * 0) -
      lam * (0 * 0) = 4 by ring] at this
    refine this.congr fun t => ?_
    have : (t : ℝ) + 2 ≠ 0 := by positivity
    simp only [spheroidalLegendreBeta, c, Pi.div_apply]
    push_cast
    rw [show 2 * ((p : ℝ) + 2 * t + 2) + 2 * m - 1 = 2 * ((p : ℝ) + m) + 3 + 4 * t by ring,
      show 2 * ((p : ℝ) + 2 * t + 2) + 2 * m + 3 = 2 * ((p : ℝ) + m) + 7 + 4 * t by ring]
    field_simp
    ring


/-- `((t+1)!)² w_{t+1}/((t!)² w_t) → 0` for a solution of `w_{t+2} + a_t w_{t+1} + b_t w_t = 0`
with `w_{t+1}/w_t → 0`, `a_t → L ≠ 0` and `(t+1)² b_t → 0`. -/
theorem tendsto_factorial_sq_ratio {a b w : ℕ → ℝ}
    (hw : ∀ t, w (t + 2) + a t * w (t + 1) + b t * w t = 0) (hev : ∀ᶠ t in atTop, w t ≠ 0)
    (hr : Tendsto (fun t => w (t + 1) / w t) atTop (𝓝 0)) {L : ℝ} (ha : Tendsto a atTop (𝓝 L))
    (hL : L ≠ 0) (hb1 : Tendsto (fun t : ℕ => ((t : ℝ) + 1) ^ 2 * b t) atTop (𝓝 0)) :
    Tendsto (fun t => ((t + 1).factorial : ℝ) ^ 2 * w (t + 1) / ((t.factorial : ℝ) ^ 2 * w t))
      atTop (𝓝 0) := by
  have hden : Tendsto (fun t => a t + w (t + 2) / w (t + 1)) atTop (𝓝 (L + 0)) :=
    ha.add (hr.comp (tendsto_add_atTop_nat 1))
  rw [add_zero] at hden
  have hlim := (hb1.neg.div hden hL)
  rw [neg_zero, zero_div] at hlim
  refine hlim.congr' ?_
  have hev2 := (tendsto_add_atTop_nat 1).eventually hev
  have hden0 := hden.eventually_ne hL
  filter_upwards [hev, hev2, hden0] with t h0 h1 h2
  have hwt := hw t
  simp only [Pi.div_apply]
  rw [Nat.factorial_succ]
  push_cast
  have hft : (t.factorial : ℝ) ≠ 0 := by exact_mod_cast t.factorial_ne_zero
  rw [div_eq_div_iff h2 (mul_ne_zero (pow_ne_zero _ hft) h0)]
  have e : w (t + 2) = -(a t * w (t + 1)) - b t * w t := by linear_combination hwt
  have k : w (t + 1) * (a t + w (t + 2) / w (t + 1)) = a t * w (t + 1) + w (t + 2) := by
    field_simp [h1]
  calc -(((t : ℝ) + 1) ^ 2 * b t) * ((t.factorial : ℝ) ^ 2 * w t)
      = (((t : ℝ) + 1) * t.factorial) ^ 2 * (w (t + 1) * (a t + w (t + 2) / w (t + 1))) := by
        rw [k, e]; ring
    _ = _ := by ring

/-- **Fundamental pair after the substitution `u_t = (t!)² w_t`** (Poincaré–Perron): for
`A_t u_{t+2} + D_t u_{t+1} + C_t u_t = 0` with `A_t, C_t ≠ 0`, `D_t/(A_t (t+2)²) → L ≠ 0` and
`C_t/A_t → K`, there are a minimal solution `u` with `u_{t+1}/u_t → 0` and a dominant solution
`e` with `u_t/e_t → 0`. -/
theorem exists_fundamentalPair_of_factorial_rescaled {A D C : ℕ → ℝ} (hA0 : ∀ t, A t ≠ 0)
    (hC0 : ∀ t, C t ≠ 0) {L K : ℝ} (hL : L ≠ 0)
    (ha : Tendsto (fun t : ℕ => D t / (A t * ((t : ℝ) + 2) ^ 2)) atTop (𝓝 L))
    (hCA : Tendsto (fun t => C t / A t) atTop (𝓝 K)) :
    ∃ u e : ℕ → ℝ,
      (∀ t, A t * u (t + 2) + D t * u (t + 1) + C t * u t = 0) ∧
      (∀ t, A t * e (t + 2) + D t * e (t + 1) + C t * e t = 0) ∧
      u 0 * e 1 - u 1 * e 0 ≠ 0 ∧ (∀ᶠ t in atTop, u t ≠ 0) ∧ (∀ᶠ t in atTop, e t ≠ 0) ∧
      Tendsto (fun t => u t / e t) atTop (𝓝 0) ∧
      Tendsto (fun t => u (t + 1) / u t) atTop (𝓝 0) := by
  set a : ℕ → ℝ := fun t => D t / (A t * ((t : ℝ) + 2) ^ 2)
  set b : ℕ → ℝ := fun t => C t / (A t * (((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 2) ^ 2))
  have hinv : ∀ c : ℝ, Tendsto (fun t : ℕ => (((t : ℝ) + c) ^ 2)⁻¹) atTop (𝓝 0) :=
    fun c => ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have hb1 : Tendsto (fun t : ℕ => ((t : ℝ) + 1) ^ 2 * b t) atTop (𝓝 0) := by
    have := hCA.mul (hinv 2)
    rw [mul_zero] at this
    refine this.congr fun t => ?_
    simp only [b]
    have : (t : ℝ) + 1 ≠ 0 := by positivity
    have : (t : ℝ) + 2 ≠ 0 := by positivity
    have := hA0 t
    field_simp
  have hb : Tendsto b atTop (𝓝 0) := by
    have := hb1.mul (hinv 1)
    rw [zero_mul] at this
    refine this.congr fun t => ?_
    have : (t : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hb0 : ∀ t, b t ≠ 0 := fun t => div_ne_zero (hC0 t) (mul_ne_zero (hA0 t) (by positivity))
  obtain ⟨w, w', hw, hw', hW, hev, hr, -, hww⟩ :=
    exists_fundamental_pair_of_recurrence (𝕜 := ℝ) (ρ₁ := 0) (ρ₂ := -L)
      (by simpa using hL) (by simpa using ha) (by simpa using hb) hb0
  have hf : ∀ t : ℕ, ((t.factorial : ℕ) : ℝ) ≠ 0 := fun t => by exact_mod_cast t.factorial_ne_zero
  have hrec : ∀ x : ℕ → ℝ, (∀ t, x (t + 2) + a t * x (t + 1) + b t * x t = 0) → ∀ t,
      A t * (((t + 2).factorial : ℝ) ^ 2 * x (t + 2)) +
        D t * (((t + 1).factorial : ℝ) ^ 2 * x (t + 1)) +
          C t * ((t.factorial : ℝ) ^ 2 * x t) = 0 := by
    intro x hx t
    have h := hx t
    have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
    have := hA0 t
    simp only [a, b] at h
    field_simp at h
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    linear_combination ((t.factorial : ℝ)) ^ 2 * h
  refine ⟨fun t => (t.factorial : ℝ) ^ 2 * w t, fun t => (t.factorial : ℝ) ^ 2 * w' t,
    hrec w hw, hrec w' hw', ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hW
  · exact hev.mono fun t h => mul_ne_zero (pow_ne_zero _ (hf t)) h.1
  · exact hev.mono fun t h => mul_ne_zero (pow_ne_zero _ (hf t)) h.2
  · refine hww.congr fun t => ?_
    rw [mul_div_mul_left _ _ (pow_ne_zero _ (hf t))]
  · exact tendsto_factorial_sq_ratio hw (hev.mono fun t h => h.1) hr ha hL hb1


/-- `α_k ≠ 0` for the coefficients 30.3.7 when `γ² ≠ 0`. -/
theorem spheroidalLegendreAlpha_ne_zero (m : ℕ) {γ2 : ℝ} (hγ : γ2 ≠ 0) (k : ℕ) :
    spheroidalLegendreAlpha m γ2 k ≠ 0 := by
  simp only [spheroidalLegendreAlpha]
  exact div_ne_zero (mul_ne_zero hγ (by positivity)) (by positivity)

/-- `γ_k ≠ 0` for `k ≥ 2` for the coefficients 30.3.7 when `γ² ≠ 0`. -/
theorem spheroidalLegendreGamma_ne_zero (m : ℕ) {γ2 : ℝ} (hγ : γ2 ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    spheroidalLegendreGamma m γ2 k ≠ 0 := by
  simp only [spheroidalLegendreGamma]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < 2 * (k : ℝ) + 2 * m - 3 := by
    have := (Nat.cast_nonneg (α := ℝ) m); linarith
  have h3 : (0 : ℝ) < 2 * (k : ℝ) + 2 * m - 1 := by linarith
  exact div_ne_zero (mul_ne_zero hγ (mul_ne_zero h1.ne' (by positivity)))
    (mul_ne_zero h2.ne' h3.ne')

/-- **A fundamental pair for the recurrence with the coefficients 30.3.7** along `j = p + 2t`:
a minimal solution `u` with `u_{t+1}/u_t → 0` and a dominant solution `e` with `u_t/e_t → 0`. -/
theorem exists_spheroidalLegendre_fundamentalPair (m : ℕ) {γ2 : ℝ} (hγ : γ2 ≠ 0) (lam : ℝ)
    (p : ℕ) :
    ∃ u e : ℕ → ℝ,
      (∀ t, spheroidalLegendreAlpha m γ2 (p + 2 * t + 2) * u (t + 2) +
        (spheroidalLegendreBeta m γ2 (p + 2 * t + 2) - lam) * u (t + 1) +
        spheroidalLegendreGamma m γ2 (p + 2 * t + 2) * u t = 0) ∧
      (∀ t, spheroidalLegendreAlpha m γ2 (p + 2 * t + 2) * e (t + 2) +
        (spheroidalLegendreBeta m γ2 (p + 2 * t + 2) - lam) * e (t + 1) +
        spheroidalLegendreGamma m γ2 (p + 2 * t + 2) * e t = 0) ∧
      u 0 * e 1 - u 1 * e 0 ≠ 0 ∧ (∀ᶠ t in atTop, u t ≠ 0) ∧ (∀ᶠ t in atTop, e t ≠ 0) ∧
      Tendsto (fun t => u t / e t) atTop (𝓝 0) ∧
      Tendsto (fun t => u (t + 1) / u t) atTop (𝓝 0) := by
  obtain ⟨hAl, hCl, hBl⟩ := tendsto_spheroidalLegendre_coeffs m γ2 lam p
  have hγ4 : γ2 / 4 ≠ 0 := div_ne_zero hγ (by norm_num)
  have ha := hBl.div hAl hγ4
  rw [show (4 : ℝ) / (γ2 / 4) = 16 / γ2 by field_simp; ring] at ha
  have hCA := hCl.div hAl hγ4
  rw [div_self hγ4] at hCA
  refine exists_fundamentalPair_of_factorial_rescaled
    (fun t => spheroidalLegendreAlpha_ne_zero m hγ _)
    (fun t => spheroidalLegendreGamma_ne_zero m hγ (by omega)) (by simpa using hγ)
    (ha.congr fun t => ?_) hCA
  simp only [Pi.div_apply]
  have : (t : ℝ) + 2 ≠ 0 := by positivity
  field_simp


/-- **The Legendre-series step** (DLMF §30.8): a solution `F` of the three-term recurrence with
the coefficients 30.3.7 on the parity class `q`, including the bottom equation, decaying faster
than every geometric sequence and not identically zero, gives the nonzero factor
`g = ∑ₛ Fₛ (d/dz)^m P_{m+q+2s}` of parity `q`. -/
def LegendreSeriesStep (m : ℕ) (γ2 lam : ℝ) (q : ℕ) : Prop :=
  ∀ F : ℕ → ℂ,
    (∀ s, (spheroidalLegendreAlpha m γ2 (q + 2 * s + 2) : ℂ) * F (s + 2) +
      ((spheroidalLegendreBeta m γ2 (q + 2 * s + 2) - lam : ℝ) : ℂ) * F (s + 1) +
      (spheroidalLegendreGamma m γ2 (q + 2 * s + 2) : ℂ) * F s = 0) →
    (spheroidalLegendreAlpha m γ2 q : ℂ) * F 1 +
      ((spheroidalLegendreBeta m γ2 q - lam : ℝ) : ℂ) * F 0 = 0 →
    (∀ R : ℝ, 0 < R → Tendsto (fun s => ‖F s‖ * R ^ s) atTop (𝓝 0)) → F ≠ 0 →
    ∃ g : ℂ → ℂ, IsSpheroidalFactor m γ2 lam g ∧ g ≠ 0 ∧ (q = 1 → g 0 = 0) ∧
      (q = 0 → deriv g 0 = 0)

/-- **Roots of 30.3.5 are eigenvalues, coefficients 30.3.7**, given the Legendre-series step. -/
theorem spheroidal_eigenvalue_of_cf_legendre_of_series {m : ℕ} {γ2 : ℝ} (hγ : γ2 ≠ 0) (p : ℕ)
    (lam : ℝ) (v : ℂ) (hser : LegendreSeriesStep m γ2 lam (p % 2))
    (hcont : (DLMF.Core.continuedFractionContinuants
        (fun i => ((if i = 0 then 1 else -1) * (spheroidalLegendreAlpha m γ2 (p - 2 - 2 * i) *
          spheroidalLegendreGamma m γ2 (p - 2 * i)) : ℂ))
        (fun i => ((spheroidalLegendreBeta m γ2 (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0
          (p / 2)).2.1 ≠ 0)
    (hcf : DLMF.Core.HasContinuedFraction
        (fun i => ((if i = 0 then 1 else -1) * (spheroidalLegendreAlpha m γ2 (p + 2 * i) *
          spheroidalLegendreGamma m γ2 (p + 2 * i + 2)) : ℂ))
        (fun i => ((spheroidalLegendreBeta m γ2 (p + 2 * i + 2) - lam : ℝ) : ℂ)) v)
    (heq : ((spheroidalLegendreBeta m γ2 p - lam : ℝ) : ℂ) - DLMF.Core.continuedFractionTail
        (fun i => ((if i = 0 then 1 else -1) * (spheroidalLegendreAlpha m γ2 (p - 2 - 2 * i) *
          spheroidalLegendreGamma m γ2 (p - 2 * i)) : ℂ))
        (fun i => ((spheroidalLegendreBeta m γ2 (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2) = v) :
    ∃ j : ℕ, lam = spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2 := by
  obtain ⟨u, e, hu, he, hW, huev, heev, hue, hu1⟩ :=
    exists_spheroidalLegendre_fundamentalPair m hγ lam p
  have hα : ∀ j, spheroidalLegendreAlpha m γ2 j ≠ 0 := spheroidalLegendreAlpha_ne_zero m hγ
  have hγ' : ∀ j, 2 ≤ j → spheroidalLegendreGamma m γ2 j ≠ 0 := fun j hj =>
    spheroidalLegendreGamma_ne_zero m hγ hj
  obtain ⟨hu0, hv⟩ := eq_of_hasContinuedFraction_right hα hγ' hu he hW huev heev hue hcf
  obtain ⟨F, hFr, hrec, hbot⟩ := exists_solution_of_cf_equation (u := fun i => (u i : ℂ)) hα hγ'
    (fun i => by exact_mod_cast hu i) (by exact_mod_cast hu0) hcont
    (by rw [heq, hv]; push_cast; ring)
  obtain ⟨hF, hF0⟩ := decay_of_minimal hFr hu1 huev hu0
  obtain ⟨g, hg, hne, h0, h1⟩ := hser F hrec hbot hF hF0
  exact exists_eq_spheroidalEigenvalue_of_factor hg hne (Nat.mod_lt _ two_pos) h0 h1


/-- **The continued-fraction equation, roots are eigenvalues** (DLMF 30.3.5–30.3.7), in the form
of `exists_eq_spheroidalEigenvalue_of_continuedFraction_equation`, given the Legendre-series step
for the coefficients 30.3.7. -/
theorem spheroidal_eigenvalue_of_cf_of_series {m : ℕ} {γ2 : ℝ} (alt : Bool) (p : ℕ) (lam : ℝ)
    (v : ℂ) (hser : alt = true → γ2 ≠ 0 → LegendreSeriesStep m γ2 lam (p % 2)) :
    let α : ℕ → ℝ := if alt then spheroidalLegendreAlpha m γ2 else spheroidalPowerAlpha m γ2
    let β : ℕ → ℝ := if alt then spheroidalLegendreBeta m γ2 else spheroidalPowerBeta m γ2
    let γ : ℕ → ℝ := if alt then spheroidalLegendreGamma m γ2 else spheroidalPowerGamma m γ2
    (DLMF.Core.continuedFractionContinuants
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2)).2.1 ≠ 0 →
    DLMF.Core.HasContinuedFraction
        (fun i => ((if i = 0 then 1 else -1) * (α (p + 2 * i) * γ (p + 2 * i + 2)) : ℂ))
        (fun i => ((β (p + 2 * i + 2) - lam : ℝ) : ℂ)) v →
    ((β p - lam : ℝ) : ℂ) - DLMF.Core.continuedFractionTail
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2) = v →
    ∃ j : ℕ, lam = spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2 := by
  intro α β γ hcont hcf heq
  cases alt with
  | false => exact spheroidal_eigenvalue_of_cf_power' p lam v hcont hcf heq
  | true =>
    rcases eq_or_ne γ2 0 with rfl | hγ
    · refine ⟨p / 2, ?_⟩
      have hγ0 : ∀ k, spheroidalLegendreGamma m 0 k = 0 := fun k => by
        simp [spheroidalLegendreGamma]
      rw [eq_beta_of_cf_of_gamma_eq_zero hγ0 hcf heq, show m + p % 2 + 2 * (p / 2) =
        m + p by omega, spheroidalEigenvalue_gamma_zero (by omega)]
      simp only [β, ↓reduceIte, spheroidalLegendreBeta]
      push_cast
      ring
    · exact spheroidal_eigenvalue_of_cf_legendre_of_series hγ p lam v (hser rfl hγ) hcont hcf heq

/-- **The continued-fraction equation, roots are eigenvalues** (DLMF 30.3.5–30.3.7), in the
form of `exists_eq_spheroidalEigenvalue_of_continuedFraction_equation`. -/
theorem spheroidal_eigenvalue_of_continuedFraction_root {m : ℕ} {γ2 : ℝ} (alt : Bool) (p : ℕ) (lam :
    ℝ) (v : ℂ) :
    let α : ℕ → ℝ := if alt then spheroidalLegendreAlpha m γ2 else spheroidalPowerAlpha m γ2
    let β : ℕ → ℝ := if alt then spheroidalLegendreBeta m γ2 else spheroidalPowerBeta m γ2
    let γ : ℕ → ℝ := if alt then spheroidalLegendreGamma m γ2 else spheroidalPowerGamma m γ2
    (DLMF.Core.continuedFractionContinuants
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2)).2.1 ≠ 0 →
    DLMF.Core.HasContinuedFraction
        (fun i => ((if i = 0 then 1 else -1) * (α (p + 2 * i) * γ (p + 2 * i + 2)) : ℂ))
        (fun i => ((β (p + 2 * i + 2) - lam : ℝ) : ℂ)) v →
    ((β p - lam : ℝ) : ℂ) - DLMF.Core.continuedFractionTail
        (fun i => ((if i = 0 then 1 else -1) * (α (p - 2 - 2 * i) * γ (p - 2 * i)) : ℂ))
        (fun i => ((β (p - 2 - 2 * i) - lam : ℝ) : ℂ)) 0 (p / 2) = v →
    ∃ j : ℕ, lam = spheroidalEigenvalue (m + p % 2 + 2 * j) m γ2 :=
  spheroidal_eigenvalue_of_cf_of_series alt p lam v fun _ _ F hrec hbot hF hne =>
    exists_factor_of_legendre_coeffs m γ2 lam (Nat.mod_lt _ two_pos) F hrec hbot hF hne

end DLMF.Spheroidal
