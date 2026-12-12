/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.OrthogonalPolynomials.QuadratureAndKernels
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import DLMFMathlib.Analysis.Calculus.IteratedDeriv.Rolle
import DLMFMathlib.Analysis.Calculus.Polynomial.StepInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.RingTheory.Polynomial.HermiteInterpolation

/-!
# Gaussian quadrature derivative weights and exact remainder

Temme, *Special Functions*, Theorem 6.5, pp. 138–141. Squared norms are
retained, so the statements do not require orthonormal normalization. The error proof uses
TauCeti’s Hermite interpolation and its iterated derivatives of polynomials.
-/

public section

open Filter MeasureTheory Polynomial Set
open scoped Topology

namespace DLMF.OrthogonalPolynomials

/-- Gaussian weights expressed through consecutive orthogonal polynomials and a derivative.
Temme, *Special Functions*, Theorem 6.5; Andrews–Askey–Roy,
§5.3. -/
theorem gaussWeight_eq_derivative_quotient {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (hp : IsOrthogonalPolynomials μ p) {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (hx : Function.Injective x) (hroot : ∀ i, (p n).eval (x i) = 0)
    (i : Fin n) :
    gaussWeight μ x i =
      -squaredNorm μ p n * (p (n + 1)).leadingCoeff /
        ((p n).leadingCoeff * (p n).derivative.eval (x i) * (p (n + 1)).eval (x i)) := by
  have hkernel := gaussWeight_inv_eq_kernel hp hn x hx hroot i
  have hdiff : christoffelDarbouxKernel μ p n (x i) (x i) =
      christoffelDarbouxKernel μ p (n - 1) (x i) (x i) := by
    have h := kernel_difference μ p (n - 1) (x i) (x i)
    rw [Nat.sub_add_cancel hn, hroot i, zero_mul, zero_div] at h
    exact sub_eq_zero.mp h
  rw [← hdiff, christoffel_darboux_diagonal hp n (x i), hroot i, mul_zero,
    zero_sub] at hkernel
  have he := congrArg (fun v : ℝ => v⁻¹) hkernel
  rw [inv_inv] at he
  rw [he]
  simp only [mul_inv, inv_neg, div_eq_mul_inv, inv_inv]
  ring

/-- The Hermite interpolant of the values and first derivatives at the Gaussian nodes. -/
private theorem exists_gauss_hermite_interpolant {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : Function.Injective x) (f : ℝ → ℝ) :
    ∃ q : ℝ[X], q.natDegree < 2 * n ∧ (∀ i, q.eval (x i) = f (x i)) ∧
      (∀ i, q.derivative.eval (x i) = deriv f (x i)) := by
  let jet (i : Fin n) (k : Fin 2) : ℝ :=
    if k.val = 0 then f (x i) else deriv f (x i)
  obtain ⟨q, hq⟩ := (TauCeti.ordinaryHermiteJet_bijective hx (fun _ => 2)
    (fun _ k _ => isUnit_iff_ne_zero.mpr (by positivity : (k.factorial : ℝ) ≠ 0))).2 jet
  have hdeg : (q : ℝ[X]).degree < (2 * n : ℕ) := by
    simpa [Nat.mul_comm] using (Polynomial.mem_degreeLT.mp q.property)
  have hnat : (q : ℝ[X]).natDegree < 2 * n := by
    by_cases hzero : (q : ℝ[X]) = 0
    · rw [hzero, natDegree_zero]
      omega
    · exact (Polynomial.natDegree_lt_iff_degree_lt hzero).mpr hdeg
  refine ⟨q, hnat, ?_, ?_⟩
  · intro i
    have h := congrFun (congrFun hq i) (0 : Fin 2)
    simpa [TauCeti.ordinaryHermiteJet_apply, jet] using h
  · intro i
    have h := congrFun (congrFun hq i) (1 : Fin 2)
    simpa [TauCeti.ordinaryHermiteJet_apply, jet] using h

/-- Repeated Rolle after adding an extra zero to the double zeros at the Gaussian nodes. -/
private theorem exists_iteratedDeriv_eq_zero_of_gauss_hermite_zeros
    {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : Function.Injective x) {a b : ℝ}
    (hinside : ∀ i, x i ∈ Ioo a b) {g : ℝ → ℝ} (hg : ContDiffOn ℝ (2 * n) g (Ioo a b))
    (hvalue : ∀ i, g (x i) = 0) (hderiv : ∀ i, deriv g (x i) = 0)
    {t : ℝ} (ht : t ∈ Ioo a b) (htne : t ∉ range x) (htzero : g t = 0) :
    ∃ ξ ∈ Ioo a b, iteratedDeriv (2 * n) g ξ = 0 := by
  classical
  let nodes : Finset ℝ := Finset.univ.image x
  have hnodes : ∀ z ∈ nodes, z ∈ Ioo a b := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hinside i
  have ht' : t ∉ nodes := fun hz => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz
    exact htne ⟨i, hi⟩
  have hcard : nodes.card = n := by
    simp only [nodes, Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  obtain ⟨gaps, hgapcard, hdisj, hgapzero, hgapmem⟩ := Real.exists_finset_deriv_eq_zero_disjoint
    hg.continuousOn (Finset.insert_nonempty _ _)
    (fun z hz => (Finset.mem_insert.mp hz).elim (fun h => h ▸ ht) (hnodes z))
    (fun z hz => (Finset.mem_insert.mp hz).elim (fun h => h ▸ htzero) (fun hz => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hvalue i))
  rw [Finset.card_insert_of_notMem ht', hcard] at hgapcard
  have hcross : Disjoint nodes gaps :=
    hdisj.mono_left (Finset.subset_insert _ _)
  let firstZeros := nodes ∪ gaps
  have hfirstCard : firstZeros.card = 2 * n := by
    rw [Finset.card_union_of_disjoint hcross, hcard]
    omega
  have hfirstMem (z : ℝ) (hz : z ∈ firstZeros) : z ∈ Ioo a b :=
    (Finset.mem_union.mp hz).elim (hnodes z) (hgapmem z)
  have hfirstZero (z : ℝ) (hz : z ∈ firstZeros) : iteratedDeriv 1 g z = 0 := by
    rw [iteratedDeriv_one]
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hderiv i
    · exact hgapzero z hz
  let derivatives (k : ℕ) := iteratedDeriv (k + 1) g
  have hchain (k : ℕ) (hk : k < 2 * n - 1) (z : ℝ) (hz : z ∈ Ioo a b) :
      HasDerivAt (derivatives k) (derivatives (k + 1) z) z := by
    have horder : k + 1 < 2 * n := by omega
    have hd := hg.differentiableOn_iteratedDerivWithin (by exact_mod_cast horder)
      (m := k + 1) isOpen_Ioo.uniqueDiffOn z hz
    have hdiff := hd.differentiableAt (isOpen_Ioo.mem_nhds hz)
    have heq : iteratedDerivWithin (k + 1) g (Ioo a b) =ᶠ[𝓝 z] derivatives k :=
      Filter.Eventually.mono (isOpen_Ioo.eventually_mem hz)
        (iteratedDerivWithin_of_isOpen isOpen_Ioo)
    have hresult := (hdiff.congr_of_eventuallyEq heq.symm).hasDerivAt
    simpa only [derivatives, iteratedDeriv_succ (n := k + 1)] using hresult
  obtain ⟨lastZeros, hlastMem, hlastZero, hlastCard⟩ :=
    Real.exists_card_le_card_add_of_hasDerivAt_on_Ioo hchain hfirstMem hfirstZero
  have hlastPos : 0 < lastZeros.card := by omega
  obtain ⟨ξ, hξ⟩ := Finset.card_pos.mp hlastPos
  have horder : 2 * n - 1 + 1 = 2 * n := by omega
  exact ⟨ξ, hlastMem _ hξ, by simpa only [derivatives, horder] using hlastZero _ hξ⟩


/-- Dividing by the squared node polynomial gives the Hermite interpolation remainder. -/
private theorem exists_iteratedDeriv_eq_gauss_hermite_remainder
    {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : Function.Injective x) {a b : ℝ}
    (hinside : ∀ i, x i ∈ Ioo a b) {g : ℝ → ℝ} (hg : ContDiffOn ℝ (2 * n) g (Ioo a b))
    (hvalue : ∀ i, g (x i) = 0) (hderiv : ∀ i, deriv g (x i) = 0)
    {p : ℝ[X]} (hdeg : p.natDegree = n) (hroots : ∀ i, p.eval (x i) = 0)
    {t : ℝ} (ht : t ∈ Ioo a b) (htne : t ∉ range x) (hpt : p.eval t ≠ 0) :
    ∃ ξ ∈ Ioo a b,
      iteratedDeriv (2 * n) g ξ * p.eval t ^ 2 = g t * ((2 * n).factorial : ℝ) *
        p.leadingCoeff ^ 2 := by
  let c := g t / p.eval t ^ 2
  let square : ℝ[X] := p ^ 2
  let error : ℝ → ℝ := fun z => g z - c * square.eval z
  have hsquare : ContDiff ℝ (2 * n) square.eval := by
    have heval : (fun y : ℝ => square.aeval y) = square.eval := by
      funext y
      rfl
    rw [← heval]
    exact square.contDiff_aeval (𝕜 := ℝ) (2 * n)
  have hcorrected : ContDiffOn ℝ (2 * n) error (Ioo a b) :=
    hg.sub (contDiff_const.mul hsquare).contDiffOn
  have hzero (i : Fin n) : error (x i) = 0 := by
    simp only [error, square, hvalue, eval_pow, hroots, zero_pow (by decide : 2 ≠ 0), mul_zero,
      sub_zero]
  have hstationary (i : Fin n) : deriv error (x i) = 0 := by
    have hgd := (hg.contDiffAt (isOpen_Ioo.mem_nhds (hinside i))).differentiableAt
      (by exact_mod_cast (show 2 * n ≠ 0 by omega))
    have he := (hgd.hasDerivAt.fun_sub ((square.hasDerivAt (x i)).const_mul c)).deriv
    dsimp only [error]
    rw [he]
    simp only [square, derivative_sq, eval_mul, eval_C, hroots, hderiv, mul_zero,
      zero_mul, sub_zero]
  have htextra : error t = 0 := by
    dsimp only [error, square, c]
    rw [eval_pow, div_mul_cancel₀ _ (pow_ne_zero _ hpt), sub_self]
  obtain ⟨ξ, hξ, hξzero⟩ := exists_iteratedDeriv_eq_zero_of_gauss_hermite_zeros
    hn hx hinside hcorrected hzero hstationary ht htne htextra
  have hdegsq : square.natDegree = 2 * n := by
    dsimp only [square]
    rw [natDegree_pow, hdeg, Nat.mul_comm]
  have htop : iteratedDeriv (2 * n) square.eval ξ =
      ((2 * n).factorial : ℝ) * p.leadingCoeff ^ 2 := by
    rw [iteratedDeriv_eq_factorial_mul_eval_hasseDeriv, ← hdegsq, hasseDeriv_natDegree_eq_C,
      eval_C, leadingCoeff_pow]
  have hgξ := hg.contDiffAt (isOpen_Ioo.mem_nhds hξ)
  dsimp only [error] at hξzero
  rw [iteratedDeriv_fun_sub (n := 2 * n) hgξ (contDiff_const.mul hsquare).contDiffAt,
    iteratedDeriv_const_mul_field, htop] at hξzero
  refine ⟨ξ, hξ, ?_⟩
  have heq := sub_eq_zero.mp hξzero
  rw [heq]
  dsimp only [c]
  field_simp

/-- If the highest derivative of a quadrature Hermite remainder is positive, its integral
is positive because the squared orthogonal polynomial is positive away from the nodes. -/
private theorem integral_gauss_hermite_remainder_pos_of_iteratedDeriv_pos
    {μ : Measure ℝ} {p : ℕ → ℝ[X]} (hp : IsOrthogonalPolynomials μ p)
    {a b : ℝ} (hab : a < b) (hsupport : μ (Icc a b)ᶜ = 0)
    (hpositive : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → 0 < μ (Ioo c d))
    {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : Function.Injective x)
    (hroot : ∀ i, (p n).eval (x i) = 0) (hinside : ∀ i, x i ∈ Ioo a b)
    {v : ℝ → ℝ} (hv : ContDiffOn ℝ (2 * n) v (Icc a b))
    (hv0 : ∀ i, v (x i) = 0) (hv1 : ∀ i, deriv v (x i) = 0) (hvi : Integrable v μ)
    (hvDer : ∀ z ∈ Ioo a b, 0 < iteratedDeriv (2 * n) v z) : 0 < ∫ t : ℝ, v t ∂μ := by
  have hvPos (t : ℝ) (ht : t ∈ Ioo a b) (htne : t ∉ range x) : 0 < v t := by
    have hpt : (p n).eval t ≠ 0 := by
      simpa only [Algebra.algebraMap_self, eval₂_id] using eval₂_ne_zero_of_ne_gauss_nodes
        (A := ℝ) hp n x hx hroot (z := t) (fun i hi => htne ⟨i, by simpa using hi.symm⟩)
    obtain ⟨ξ, hξ, heq⟩ := exists_iteratedDeriv_eq_gauss_hermite_remainder hn hx hinside
      (hv.mono Ioo_subset_Icc_self) hv0 hv1 (hp.1 n) hroot ht htne hpt
    have hmul := mul_pos (hvDer _ hξ) (sq_pos_of_ne_zero hpt)
    rw [heq] at hmul
    exact pos_of_mul_pos_left (pos_of_mul_pos_left hmul (sq_nonneg _)) (by positivity)
  have hvNonnegIoo (t : ℝ) (ht : t ∈ Ioo a b) : 0 ≤ v t := by
    by_cases h : t ∈ range x
    · obtain ⟨i, rfl⟩ := h
      exact (hv0 i).ge
    · exact (hvPos t ht h).le
  have hvNonneg : ∀ᵐ t ∂μ, 0 ≤ v t := by
    have haem : ∀ᵐ t ∂μ, t ∈ Icc a b := ae_iff.mpr hsupport
    filter_upwards [haem] with t ht
    rw [← closure_Ioo hab.ne] at ht
    exact le_on_closure hvNonnegIoo continuousOn_const
      ((closure_Ioo hab.ne).symm ▸ hv.continuousOn) ht
  have hne : (Finset.univ.image x).Nonempty :=
    ⟨x ⟨0, hn⟩, Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
  let leftmost := (Finset.univ.image x).min' hne
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  have hleft : leftmost ∈ Ioo a b := by
    dsimp only [leftmost]
    rw [← hi]
    exact hinside i
  apply (integral_pos_iff_support_of_nonneg_ae hvNonneg hvi).mpr
  apply lt_of_lt_of_le (hpositive a leftmost le_rfl hleft.1 hleft.2.le) (measure_mono ?_)
  intro t ht
  have htne : t ∉ range x := fun ⟨i, hi⟩ => ht.2.not_ge
    (hi ▸ (Finset.min'_le _ _ (Finset.mem_image_of_mem x (Finset.mem_univ i))))
  exact (hvPos _ ⟨ht.1, ht.2.trans hleft.2⟩ htne).ne'

/-- A quadrature Hermite remainder with zero integral has a zero in its highest derivative. -/
private theorem exists_iteratedDeriv_eq_zero_of_integral_gauss_hermite_remainder
    {μ : Measure ℝ} {p : ℕ → ℝ[X]} (hp : IsOrthogonalPolynomials μ p)
    {a b : ℝ} (hab : a < b) (hsupport : μ (Icc a b)ᶜ = 0)
    (hpositive : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → 0 < μ (Ioo c d))
    {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : Function.Injective x)
    (hroot : ∀ i, (p n).eval (x i) = 0) (hinside : ∀ i, x i ∈ Ioo a b)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ (2 * n) g (Icc a b))
    (hvalue : ∀ i, g (x i) = 0) (hderiv : ∀ i, deriv g (x i) = 0)
    (hInt : Integrable g μ) (hIntZero : ∫ t : ℝ, g t ∂μ = 0) :
    ∃ ξ ∈ Ioo a b, iteratedDeriv (2 * n) g ξ = 0 := by
  classical
  have hInside := hg.mono Ioo_subset_Icc_self
  let integralPos {v : ℝ → ℝ} := integral_gauss_hermite_remainder_pos_of_iteratedDeriv_pos
    hp hab hsupport hpositive hn hx hroot hinside (v := v)
  by_contra! hne
  have hc : ContinuousOn (iteratedDeriv (2 * n) g) (Ioo a b) :=
    (hInside.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn).congr
      (fun z hz => (iteratedDerivWithin_of_isOpen isOpen_Ioo hz).symm)
  obtain ⟨z, hz⟩ := exists_between hab
  rcases lt_or_gt_of_ne (hne z hz) with hzneg | hzpos
  · have hnegative (t : ℝ) (ht : t ∈ Ioo a b) : iteratedDeriv (2 * n) g t < 0 := by
      by_contra! h
      obtain ⟨ξ, hξ, hz⟩ := isPreconnected_Ioo.intermediate_value hz ht hc ⟨hzneg.le, h⟩
      exact hne _ hξ hz
    have hneg : ContDiffOn ℝ (2 * n) (fun t => -g t) (Icc a b) := hg.neg
    have h := integralPos hneg (fun i => by rw [hvalue, neg_zero])
      (fun i => by
        have he : deriv (fun z => -g z) (x i) = -deriv g (x i) := deriv.neg
        rw [he, hderiv, neg_zero]) hInt.neg (fun t ht => by
        rw [iteratedDeriv_fun_neg]
        exact neg_pos.mpr (hnegative _ ht))
    rw [integral_neg, hIntZero, neg_zero] at h
    exact (lt_irrefl _ h)
  · have hpositiveDer (t : ℝ) (ht : t ∈ Ioo a b) : 0 < iteratedDeriv (2 * n) g t := by
      by_contra! h
      obtain ⟨ξ, hξ, hz⟩ := isPreconnected_Ioo.intermediate_value ht hz hc ⟨h, hzpos.le⟩
      exact hne _ hξ hz
    have h := integralPos hg hvalue hderiv hInt hpositiveDer
    rw [hIntZero] at h
    exact (lt_irrefl _ h)


/-- Choosing the square coefficient to match the Gaussian quadrature error produces
an integrable Hermite remainder with zero integral. -/
private theorem integrable_and_integral_eq_zero_gauss_hermite_remainder
    {μ : Measure ℝ} {p : ℕ → ℝ[X]} (hp : IsOrthogonalPolynomials μ p)
    {a b : ℝ} (hsupport : μ (Icc a b)ᶜ = 0) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : Function.Injective x) (hroot : ∀ i, (p n).eval (x i) = 0)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) {q : ℝ[X]} (hqdeg : q.natDegree < 2 * n)
    (hqval : ∀ i, q.eval (x i) = f (x i)) {c : ℝ}
    (hc : c * squaredNorm μ p n = (∫ t : ℝ, f t ∂μ) - ∑ i, gaussWeight μ x i * f (x i)) :
    Integrable (fun t => f t - q.eval t - c * (p n ^ 2).eval t) μ ∧
      (∫ t, f t - q.eval t - c * (p n ^ 2).eval t ∂μ) = 0 := by
  let square : ℝ[X] := p n ^ 2
  have hmass := hp.integrable_mul (1 : ℝ[X]) 1
  have : IsFiniteMeasure μ :=
    (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp (by simpa using hmass)
  have haem : ∀ᵐ t ∂μ, t ∈ Icc a b := ae_iff.mpr hsupport
  have hfInt : Integrable f μ := (Measure.restrict_eq_self_of_ae_mem haem) ▸
    hf.integrableOn_compact isCompact_Icc
  have hqInt : Integrable q.eval μ := by
    simpa only [eval_one, mul_one] using hp.integrable_mul q 1
  have hsqInt : Integrable square.eval μ := by
    simpa only [square, pow_two, eval_mul] using hp.integrable_mul (p n) (p n)
  have hquad := integral_eq_sum_gaussWeight_of_natDegree_lt hp hn x hx hroot q hqdeg
  simp only [hqval] at hquad
  have hnorm : (∫ t, square.eval t ∂μ) = squaredNorm μ p n := by
    simp only [square, squaredNorm, pow_two, eval_mul]
  refine ⟨(hfInt.sub hqInt).sub (hsqInt.const_mul c), ?_⟩
  have hd := integral_sub (hfInt.sub hqInt) (hsqInt.const_mul c)
  have he := integral_sub hfInt hqInt
  simp only [Pi.sub_apply] at hd he
  -- Keep the squared polynomial folded while applying integrability and its norm identity.
  change ∫ t, f t - q.eval t - c * square.eval t ∂μ = 0
  rw [hd, he, hquad, integral_const_mul, hnorm, hc, sub_self]

/-- The Gaussian quadrature error is a derivative value times the monic squared norm.
Temme, *Special Functions*, Theorem 6.5, pp. 140–141.
For an orthonormal family this is `f^(2n)(ξ)/((2n)! κ_n²)`. -/
theorem exists_gauss_quadrature_error_eq_iteratedDeriv
    {μ : Measure ℝ} {p : ℕ → ℝ[X]} (hp : IsOrthogonalPolynomials μ p)
    {a b : ℝ} (hab : a < b) (hsupport : μ (Set.Icc a b)ᶜ = 0)
    (hpositive : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → 0 < μ (Set.Ioo c d))
    {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : Function.Injective x)
    (hroot : ∀ i, (p n).eval (x i) = 0) (hinside : ∀ i, x i ∈ Set.Ioo a b)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ (2 * n) f (Set.Icc a b)) :
    ∃ ξ ∈ Set.Ioo a b,
      (∫ t : ℝ, f t ∂μ) - ∑ i : Fin n, gaussWeight μ x i * f (x i) =
        iteratedDeriv (2 * n) f ξ * squaredNorm μ p n /
          (((2 * n).factorial : ℝ) * (p n).leadingCoeff ^ 2) := by
  obtain ⟨q, hqdeg, hqval, hqder⟩ := exists_gauss_hermite_interpolant hn hx f
  let square : ℝ[X] := p n ^ 2
  let discrepancy := (∫ t : ℝ, f t ∂μ) - ∑ i : Fin n, gaussWeight μ x i * f (x i)
  let c := discrepancy / squaredNorm μ p n
  let g (t : ℝ) := f t - q.eval t - c * square.eval t
  have hpoly (r : ℝ[X]) : ContDiff ℝ (2 * n) r.eval := by
    have heval : (fun y : ℝ => r.aeval y) = r.eval := rfl
    rw [← heval]
    exact r.contDiff_aeval (𝕜 := ℝ) (2 * n)
  have hg : ContDiffOn ℝ (2 * n) g (Icc a b) :=
    (hf.sub (hpoly q).contDiffOn).sub (contDiff_const.mul (hpoly square)).contDiffOn
  have hvalue (i : Fin n) : g (x i) = 0 := by
    simp only [g, square, hqval, sub_self, eval_pow, hroot,
      zero_pow (by decide : 2 ≠ 0), mul_zero]
  have horder : (2 * n : ℕ) ≠ 0 := by omega
  have hderiv (i : Fin n) : deriv g (x i) = 0 := by
    have hd := (hf.contDiffAt (Icc_mem_nhds (hinside i).1 (hinside i).2)).differentiableAt
      (by exact_mod_cast horder)
    have he := ((hd.hasDerivAt.fun_sub (q.hasDerivAt (x i))).fun_sub
      ((square.hasDerivAt (x i)).const_mul c)).deriv
    dsimp only [g]
    rw [he]
    simp only [hqder, square, derivative_sq, eval_mul, hroot, sub_self, mul_zero, zero_mul]
  have hnormNonzero : squaredNorm μ p n ≠ 0 := (hp.2.2.1 n).ne'
  obtain ⟨hgInt, hgIntZero⟩ := integrable_and_integral_eq_zero_gauss_hermite_remainder
    hp hsupport hn hx hroot hf.continuousOn hqdeg hqval (div_mul_cancel₀ _ hnormNonzero)
  obtain ⟨ξ, hξ, hξzero⟩ := exists_iteratedDeriv_eq_zero_of_integral_gauss_hermite_remainder
    hp hab hsupport hpositive hn hx hroot hinside hg hvalue hderiv hgInt hgIntZero
  have hqtop : iteratedDeriv (2 * n) q.eval ξ = 0 := by
    rw [iteratedDeriv_eq_factorial_mul_eval_hasseDeriv,
      hasseDeriv_eq_zero_of_lt_natDegree _ _ hqdeg, eval_zero, mul_zero]
  have hdegree : square.natDegree = 2 * n := by
    simp only [square, natDegree_pow, hp.1, Nat.mul_comm]
  have hsqtop : iteratedDeriv (2 * n) square.eval ξ =
      ((2 * n).factorial : ℝ) * (p n).leadingCoeff ^ 2 := by
    rw [iteratedDeriv_eq_factorial_mul_eval_hasseDeriv, ← hdegree, hasseDeriv_natDegree_eq_C,
      eval_C, leadingCoeff_pow]
  have hfξ := hf.contDiffAt (Icc_mem_nhds hξ.1 hξ.2)
  dsimp only [g] at hξzero
  rw [iteratedDeriv_fun_sub (hfξ.sub (hpoly q).contDiffAt)
    (contDiff_const.mul (hpoly square)).contDiffAt,
    iteratedDeriv_fun_sub hfξ (hpoly q).contDiffAt, hqtop, sub_zero,
    iteratedDeriv_const_mul_field, hsqtop] at hξzero
  refine ⟨ξ, hξ, ?_⟩
  rw [sub_eq_zero.mp hξzero]
  dsimp only [c, discrepancy]
  field_simp [hnormNonzero, leadingCoeff_ne_zero.mpr (hp.ne_zero n)]

/-- The canonical Lagrange-integral Gaussian weights integrate every polynomial of degree
less than twice the number of nodes exactly. Temme, *Special Functions*, §6.1.2,
Theorem 6.5; Andrews–Askey–Roy, §5.3. -/
theorem integral_eq_sum_gaussWeight {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (hp : IsOrthogonalPolynomials μ p) {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (hx : Function.Injective x) (hroot : ∀ i, (p n).eval (x i) = 0)
    (q : ℝ[X]) (hq : q.degree < (2 * n : ℕ)) :
    (∫ t : ℝ, q.eval t ∂μ) = ∑ i : Fin n, gaussWeight μ x i * q.eval (x i) := by
  by_cases hq0 : q = 0
  · simp [hq0]
  · exact integral_eq_sum_gaussWeight_of_natDegree_lt hp hn x hx hroot q
      (by simpa only [degree_eq_natDegree hq0, Nat.cast_lt] using hq)

namespace MarkovStieltjes

/-- A polynomial equal to one at the interior endpoint exceeds the indicator on a set of positive
measure. -/
private theorem measure_pos_majorant_gap {μ : Measure ℝ} {a b u : ℝ} (hu : u ∈ Ioo a b)
    (hpositive : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → 0 < μ (Ioo c d))
    {q : ℝ[X]} (hq : q.eval u = 1) :
    0 < μ {t | (Icc a u).indicator (fun _ => (1 : ℝ)) t < q.eval t} := by
  have hopen : IsOpen {t : ℝ | (0 : ℝ) < q.eval t} := isOpen_lt continuous_const q.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen u (by simp [hq])
  let d := min (u + ε / 2) b
  have hud : u < d := lt_min (by linarith) hu.2
  have hdb : d ≤ b := min_le_right _ _
  refine (hpositive u d hu.1.le hud hdb).trans_le (measure_mono fun t ht => ?_)
  have htball : t ∈ Metric.ball u ε := by
    have huε : t < u + ε / 2 := ht.2.trans_le (min_le_left _ _)
    have hut : u < t := ht.1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  change (Icc a u).indicator (fun _ => (1 : ℝ)) t < q.eval t
  rw [indicator_of_notMem (show t ∉ Icc a u from (fun hs => ht.1.not_ge hs.2))]
  exact hball htball

/-- A polynomial vanishing at the interior endpoint lies below the indicator on a set of positive
measure. -/
private theorem measure_pos_minorant_gap {μ : Measure ℝ} {a b u : ℝ} (hu : u ∈ Ioo a b)
    (hpositive : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → 0 < μ (Ioo c d))
    {q : ℝ[X]} (hq : q.eval u = 0) :
    0 < μ {t | q.eval t < (Ico a u).indicator (fun _ => (1 : ℝ)) t} := by
  have hopen : IsOpen {t : ℝ | q.eval t < (1 : ℝ)} := isOpen_lt q.continuous continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen u (by simp [hq])
  let c := max a (u - ε / 2)
  have hcu : c < u := max_lt hu.1 (by linarith)
  have hac : a ≤ c := le_max_left _ _
  refine (hpositive c u hac hcu hu.2.le).trans_le (measure_mono fun t ht => ?_)
  have htball : t ∈ Metric.ball u ε := by
    have hεt : u - ε / 2 < t := (le_max_right _ _).trans_lt ht.1
    have htu : t < u := ht.2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  change q.eval t < (Ico a u).indicator (fun _ => (1 : ℝ)) t
  rw [indicator_of_mem (show t ∈ Ico a u from ⟨hac.trans ht.1.le, ht.2⟩)]
  exact hball htball

end MarkovStieltjes

open MarkovStieltjes in
/-- Markov–Stieltjes inequalities are strict on both outside bounds for an atom-free
measure positive on all open subintervals. Andrews–Askey–Roy, *Special Functions*,
Theorem 5.4.4, pp. 253–256. -/
theorem strict_markov_stieltjes_inequalities {μ : Measure ℝ} [NullSingletonClass μ]
    {p : ℕ → ℝ[X]} (hp : IsOrthogonalPolynomials μ p) {a b : ℝ} (hab : a < b)
    (hsupport : μ (Set.Icc a b)ᶜ = 0)
    (hpositive : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → 0 < μ (Set.Ioo c d))
    {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : StrictMono x)
    (hroot : ∀ i, (p n).eval (x i) = 0) (hinside : ∀ i, x i ∈ Set.Ioo a b) (j : Fin n) :
    (∑ i : Fin n with i < j, gaussWeight μ x i) < μ.real (Set.Icc a (x j)) ∧
      μ.real (Set.Icc a (x j)) < ∑ i : Fin n with i ≤ j, gaussWeight μ x i := by
  have integral_lt_of_ae_le_of_pos_set {μ : Measure ℝ} {f g : ℝ → ℝ}
      (hf : Integrable f μ) (hg : Integrable g μ) (hfg : f ≤ᵐ[μ] g)
      (hpos : 0 < μ {t | f t < g t}) : (∫ t, f t ∂μ) < ∫ t, g t ∂μ := by
    have hnon := (sub_nonneg_ae _ _).mpr hfg
    have hms : 0 < μ (Function.support (g - f)) := hpos.trans_le (measure_mono fun t ht => by
      exact (sub_pos.mpr (show f t < g t from ht)).ne')
    have h := (integral_pos_iff_support_of_nonneg_ae hnon (hg.sub hf)).mpr hms
    rw [show (g - f) = fun t => g t - f t from rfl, integral_sub hg hf] at h
    exact sub_pos.mp h
  have _hinterval := hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  let := hp.isFiniteMeasure
  obtain ⟨pLower, hLowerDeg, hLowerNodes, hLower⟩ := Polynomial.exists_step_minorant hx j
  obtain ⟨pUpper, hUpperDeg, hUpperNodes, hUpper⟩ := Polynomial.exists_step_majorant hx j
  have hlv : pLower.eval (x j) = 0 := by simp only [hLowerNodes, lt_irrefl, ite_false]
  have huv : pUpper.eval (x j) = 1 := by simp only [hUpperNodes, le_refl, ite_true]
  have hLowerInt : Integrable (fun t => pLower.eval t) μ :=
    by simpa using hp.integrable_mul pLower 1
  have hUpperInt : Integrable (fun t => pUpper.eval t) μ :=
    by simpa using hp.integrable_mul pUpper 1
  have hIco : Integrable ((Ico a (x j)).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator measurableSet_Ico
  have hIcc : Integrable ((Icc a (x j)).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator measurableSet_Icc
  have hle := integral_lt_of_ae_le_of_pos_set hLowerInt hIco
    (minorant_le_indicator_ae hsupport hLower)
    (measure_pos_minorant_gap (hinside j) hpositive hlv)
  have hge := integral_lt_of_ae_le_of_pos_set hIcc hUpperInt
    (Filter.Eventually.of_forall (majorant_indicator_le hUpper (a := a)))
    (measure_pos_majorant_gap (hinside j) hpositive huv)
  rw [integral_indicator_const (1 : ℝ) measurableSet_Ico, smul_eq_mul, mul_one,
    integral_eq_gaussWeight_sum_of_step_values hp x hx hroot hLowerDeg hLowerNodes] at hle
  rw [integral_indicator_const (1 : ℝ) measurableSet_Icc, smul_eq_mul, mul_one,
    integral_eq_gaussWeight_sum_of_step_values hp x hx hroot hUpperDeg hUpperNodes] at hge
  have hμ : μ.real (Ico a (x j)) = μ.real (Icc a (x j)) := by
    dsimp only [Measure.real]
    rw [measure_congr (Ico_ae_eq_Icc (μ := μ))]
  exact ⟨hμ ▸ hle, hge⟩

end DLMF.OrthogonalPolynomials
