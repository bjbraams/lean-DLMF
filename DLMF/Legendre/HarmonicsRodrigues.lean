/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import TauCeti.Analysis.Calculus.Deriv.Polynomial

public import DLMF.Legendre.Basic.Harmonics
public import DLMF.Legendre.IntegerTheory
public import DLMF.OrthogonalPolynomials.LegendreAddition
import DLMF.Legendre.HarmonicsTools
import DLMF.Legendre.Integrals.FerrersGreen
import DLMF.Legendre.SpecialValues.IntegerDegrees
import DLMF.Legendre.Connections
import DLMF.Legendre.IntegralTools.Orthogonality
import DLMF.Legendre.Ferrers
import DLMF.Legendre.FirstKindProperties
import DLMF.OrthogonalPolynomials.Differential.ChebyshevAndShifts
import DLMF.OrthogonalPolynomials.Differential.ClassicalEquations
import DLMF.OrthogonalPolynomials.Basic.Classical
import DLMF.Legendre.Basic.Properties
import DLMFMathlib.Analysis.SpecialFunctions.Gamma.Values

/-!
# Ferrers functions of integer order and spherical harmonics

Ferrers functions of integer order and the Ferrers and Rodrigues forms of spherical harmonics.

## Main results

* `ferrersPNat_eq`: the polynomial form agrees with `𝖯^m_l` on `(-1, 1)` (DLMF 14.7.8).
* `star_ferrersPNat`: the polynomial Ferrers function is real-valued.
* `sphericalHarmonic_ferrers`: the Ferrers form of `Y_{l,m}` for `m` of either sign
  (DLMF 14.30.1).
* `sphericalHarmonic_rodrigues`: the Rodrigues form (DLMF 14.30.3).
* `sphericalHarmonic_north`, `sphericalHarmonic_equator`: values at `θ = 0` and `θ = π/2`
  (DLMF 14.30.4, 14.30.5).
* `sphericalHarmonic_negative_order`, `sphericalHarmonic_parity`: DLMF 14.30.6, 14.30.7.

-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
namespace DLMF.Legendre

open DLMF.OrthogonalPolynomials

/-- DLMF 14.7.8: for natural `l, m` and `-1 < x < 1`, the explicit form `(-1)^m (1-x²)^{m/2} d^m
P_l(x)/dx^m` agrees with the Ferrers function `𝖯^m_l(x)`. -/
@[dlmf 14.7.E8]
theorem ferrersPNat_eq (l m : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ferrersPNat l m x=ferrersP l m x := by
  have hs : 1+(x:ℂ) ∈ slitPlane := Or.inl (by simp; linarith [hx.1])
  have hev : legendreP (l:ℂ) =ᶠ[𝓝 (x:ℂ)] legendrePolynomialP l := by
    filter_upwards [isOpen_one_add_mem_slitPlane.mem_nhds hs] with w hw
    rw [legendreP_nat l hw]
  rw [ferrersP_nat (l:ℂ) m hx, hev.iteratedDeriv_eq, ferrersPNat]
  have h1 : 0 ≤ 1 - x^2 := by nlinarith [hx.1, hx.2]
  congr 2
  rw [← Complex.ofReal_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1]
  congr 2; ring

/-- Derivatives of the Legendre polynomial are real on the real axis. -/
theorem iteratedDeriv_legendrePolynomialP_ofReal (l m : ℕ) (x : ℝ) :
    iteratedDeriv m (legendrePolynomialP l) (x:ℂ) =
      (((Polynomial.derivative^[m] (legendrePolynomial l)).eval x : ℝ) : ℂ) := by
  have hf : legendrePolynomialP l = fun z => ((legendrePolynomial l).map ofRealHom).eval z :=
    funext (legendrePolynomialP_eq_eval l)
  rw [hf, Polynomial.iteratedDeriv, Polynomial.iterate_derivative_map]
  exact Polynomial.eval_ofReal_map_ofRealHom _ _

/-- The polynomial Ferrers function is real-valued. -/
theorem star_ferrersPNat (l m : ℕ) (x : ℝ) : star (ferrersPNat l m x) = ferrersPNat l m x := by
  rw [ferrersPNat, iteratedDeriv_legendrePolynomialP_ofReal]
  simp only [star_mul', star_pow, star_neg, star_one, Complex.star_def, Complex.conj_ofReal]

/-- DLMF 14.30.1: for `|m| ≤ l` (`m` of either sign) and `0 < θ < π`, `Y_{l,m}(θ, φ) = √((l-m)!
(2l+1)/(4π (l+m)!)) e^{imφ} 𝖯^m_l(cos θ)`. -/
@[dlmf 14.30.E1]
theorem sphericalHarmonic_ferrers (l : ℕ) (m : ℤ) (hm : m.natAbs ≤ l) {θ : ℝ} (h0 : 0 < θ)
    (hπ : θ < π) (phi : ℝ) :
    sphericalHarmonic l m θ phi=Real.sqrt
        ((((l:ℤ)-m).toNat.factorial:ℝ)*(2*l+1)/(4*π*((l:ℤ)+m).toNat.factorial))*exp
        (I*m*phi)*ferrersP l m (Real.cos θ) := by
  have hx : Real.cos θ ∈ Ioo (-1:ℝ) 1 := by
    constructor
    · rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
    · rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0
  rw [sphericalHarmonic, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.2 hm))]
  split_ifs with hneg
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -(k:ℤ) := ⟨m.natAbs, by omega⟩
    subst hk
    have hkl : k ≤ l := by simpa using hm
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    rw [show ((l:ℤ) - -(k:ℤ)).toNat = l + k by omega, show ((l:ℤ) + -(k:ℤ)).toNat = l - k by omega]
    have hG : ∀ n : ℕ, (l:ℂ) - k + 1 ≠ -n := by
      intro n h
      have : ((l - k + 1 + n : ℕ) : ℂ) = 0 := by push_cast [Nat.cast_sub hkl]; linear_combination h
      exact absurd (Nat.cast_eq_zero.1 this) (by omega)
    have hR := ferrersP_negative_integer_order (l:ℂ) k hG hx
    push_cast
    rw [hR, sphericalHarmonicNonneg, ← ferrersPNat_eq l k hx]
    have e1 : (l:ℂ) - k + 1 = ((l - k : ℕ) : ℂ) + 1 := by push_cast [Nat.cast_sub hkl]; ring
    have e2 : (l:ℂ) + k + 1 = ((l + k : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [e1, e2, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial]
    simp only [star_mul', star_ferrersPNat, Complex.star_def, Complex.conj_ofReal,
        ← Complex.exp_conj]
    set a : ℝ := ((l-k).factorial : ℝ)
    set b : ℝ := ((l+k).factorial : ℝ)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hc : 0 < (2*(l:ℝ)+1)/(4*π) := by positivity
    have hsq : Real.sqrt (a*(2*l+1)/(4*π*b)) = Real.sqrt (b*(2*l+1)/(4*π*a)) * (a/b) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ a/b), ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp
    rw [hsq]
    have hconj : (starRingEnd ℂ) (I*(k:ℂ)*(phi:ℂ)) = I*(-(k:ℂ))*phi := by
      simp [Complex.conj_ofReal]
    rw [hconj]
    push_cast
    simp only [a, b, Complex.ofReal_natCast]; ring
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = (k:ℤ) := ⟨m.natAbs, by omega⟩
    subst hk
    simp only [Int.natAbs_natCast]
    rw [show ((l:ℤ) - (k:ℤ)).toNat = l - k by omega, show ((l:ℤ) + (k:ℤ)).toNat = l + k by omega,
      sphericalHarmonicNonneg, ferrersPNat_eq l k hx]
    push_cast; ring_nf

namespace RodriguesOrder

/-- Derivatives of order `< n` of `(z²-1)ⁿ` vanish at `z = 1`. -/
private lemma iteratedDeriv_at_one (n j : ℕ) (hj : j < n) :
    iteratedDeriv j (fun z : ℂ => (z^2-1)^n) 1 = 0 := by
  set Pc : Polynomial ℂ := (Polynomial.X^2 - 1)^n
  have hf : (fun z : ℂ => (z^2-1)^n) = fun z => Pc.eval z := by funext w; simp [Pc]
  rw [hf, Polynomial.iteratedDeriv]
  have hdvd : (Polynomial.X - Polynomial.C 1)^n ∣ Pc := by
    refine pow_dvd_pow_of_dvd ⟨Polynomial.X + 1, ?_⟩ n
    simp only [map_one]; ring
  have h2 := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd j hdvd
  have h3 : (Polynomial.X - Polynomial.C (1:ℂ)) ∣ Polynomial.derivative^[j] Pc :=
    (dvd_pow_self _ (by omega)).trans h2
  exact Polynomial.dvd_iff_isRoot.mp h3

/-- Derivatives of `(z²-1)ⁿ` have the next derivative as derivative. -/
private lemma hasDerivAt (n j : ℕ) (z : ℂ) :
    HasDerivAt (iteratedDeriv j (fun z : ℂ => (z^2-1)^n))
      (iteratedDeriv (j+1) (fun z : ℂ => (z^2-1)^n) z) z := by
  set Pc : Polynomial ℂ := (Polynomial.X^2 - 1)^n
  have hf : (fun z : ℂ => (z^2-1)^n) = fun z => Pc.eval z := by funext w; simp [Pc]
  rw [hf, Polynomial.iteratedDeriv, Polynomial.iteratedDeriv,
    Function.iterate_succ_apply']
  exact Polynomial.hasDerivAt _ _

/-- The differentiated Legendre equation for derivatives of `(z²-1)ⁿ`. -/
lemma ode (n k : ℕ) (z : ℂ) :
    (z^2-1) * iteratedDeriv (n+k+2) (fun z : ℂ => (z^2-1)^n) z +
      2*(k+1)*z*iteratedDeriv (n+k+1) (fun z : ℂ => (z^2-1)^n) z =
      ((n:ℂ)-k)*(n+k+1) * iteratedDeriv (n+k) (fun z : ℂ => (z^2-1)^n) z := by
  have h := OrthogonalityIntegrals.ode n k z
  simp only [LegendreAddition.jet, iteratedDeriv_legendrePolynomialP_rodrigues] at h
  have hc : (2^n*(n.factorial:ℂ))⁻¹ ≠ 0 := by
    apply inv_ne_zero; exact mul_ne_zero (pow_ne_zero _ two_ne_zero)
        (by exact_mod_cast n.factorial_ne_zero)
  rw [show k+2+n = n+k+2 by ring, show k+1+n = n+k+1 by ring, show k+n = n+k by ring] at h
  have h' := h
  apply mul_left_cancel₀ hc
  linear_combination -h'

/-- `(n+k)! D^{n-k}(z²-1)ⁿ = (n-k)! (z²-1)^k D^{n+k}(z²-1)ⁿ` for `k ≤ n`. -/
private lemma negative_order (n k : ℕ) (hk : k ≤ n) (z : ℂ) :
    ((n+k).factorial:ℂ) * iteratedDeriv (n-k) (fun z : ℂ => (z^2-1)^n) z =
      ((n-k).factorial:ℂ) * (z^2-1)^k * iteratedDeriv (n+k) (fun z : ℂ => (z^2-1)^n) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    set G := fun j => iteratedDeriv j (fun z : ℂ => (z^2-1)^n)
    obtain ⟨a, rfl⟩ : ∃ a, n = a + (k+1) := ⟨n - (k+1), by omega⟩
    have e1 : a + (k+1) - (k+1) = a := by omega
    have e2 : a + (k+1) - k = a + 1 := by omega
    have ih' := fun z => ih (by omega) z
    rw [e2] at ih'
    rw [e1]
    set h : ℂ → ℂ := fun z => (a.factorial:ℂ) * (z^2-1)^(k+1) * G (a+(k+1)+(k+1)) z -
      ((a+(k+1)+(k+1)).factorial:ℂ) * G a z with hh
    have hd : ∀ z, HasDerivAt h 0 z := by
      intro z
      have d1 := hasDerivAt (a+(k+1)) (a+(k+1)+(k+1)) z
      have d2 := hasDerivAt (a+(k+1)) a z
      have dp : HasDerivAt (fun z : ℂ => (z^2-1)^(k+1)) ((k+1:ℕ)*(z^2-1)^k*(2*z)) z :=
        (((hasDerivAt_pow 2 z).sub_const 1).fun_pow (k+1)).congr_deriv (by simp)
      have hsum := ((dp.const_mul (a.factorial:ℂ)).mul d1).sub
          (d2.const_mul (((a+(k+1)+(k+1)).factorial:ℂ)))
      refine hsum.congr_deriv ?_
      have hode := ode (a+(k+1)) k z
      have hi := ih' z
      rw [show a+(k+1)+k+2 = a+(k+1)+(k+1)+1 by ring, show a+(k+1)+k+1 =
                                                  a+(k+1)+(k+1) by ring] at hode
      have f1 : ((a+1).factorial:ℂ) = (a+1)*a.factorial := by push_cast [Nat.factorial_succ]; ring
      have f2 : ((a+(k+1)+(k+1)).factorial:ℂ) = (a+(k+1)+k+1)*((a+(k+1)+k).factorial) := by
        rw [show a+(k+1)+(k+1) = (a+(k+1)+k)+1 by ring, Nat.factorial_succ]; push_cast; ring
      rw [f1] at hi
      rw [f2]
      push_cast at hode hi ⊢
      linear_combination (a.factorial:ℂ) * (z^2-1)^k * hode - ((a:ℂ)+(k+1)+k+1) * hi
    have hdiff : Differentiable ℂ h := fun z => (hd z).differentiableAt
    have hconst : ∀ z, h z = h 1 := fun z =>
      is_const_of_deriv_eq_zero hdiff (fun w => (hd w).deriv) z 1
    have h1 : h 1 = 0 := by
      simp only [hh, G, iteratedDeriv_at_one (a+(k+1)) a (by omega)]; simp
    have := hconst z
    rw [h1, hh] at this
    simp only [G] at this
    linear_combination -this

/-- Real-variable derivatives of `(1-x²)ˡ` through the complex polynomial `(z²-1)ˡ`. -/
private lemma iteratedDeriv_real (l j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun x : ℝ => (1-(x:ℂ)^2)^l) x =
      (-1)^l * iteratedDeriv j (fun z : ℂ => (z^2-1)^l) (x:ℂ) := by
  set R : Polynomial ℝ := (Polynomial.X^2 - 1)^l
  set p : Polynomial ℝ := (1 - Polynomial.X^2)^l
  have hp : p = Polynomial.C ((-1:ℝ)^l) * R := by
    simp only [p, R, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1, ← mul_pow]; ring_nf
  have hf : (fun x : ℝ => (1-(x:ℂ)^2)^l) = fun x : ℝ => ((p.eval x : ℝ) : ℂ) := by
    funext t; simp [p]
  have hRc : (fun z : ℂ => (z^2-1)^l) = fun z => (R.map ofRealHom).eval z := by
    funext w; simp [R]
  rw [hf, iteratedDeriv_ofReal_eval_polynomial, hRc, Polynomial.iteratedDeriv]
  dsimp only
  rw [Polynomial.iterate_derivative_map, Polynomial.eval_ofReal_map_ofRealHom, hp,
    Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  push_cast; ring

end RodriguesOrder

open RodriguesOrder in
/-- DLMF 14.30.3: for `|m| ≤ l` and `0 < θ < π`, `Y_{l,m}(θ, φ) = ((-1)^{l+m}/(2^l l!)) √((l-m)!
(2l+1)/(4π (l+m)!)) e^{imφ} sin^m θ · d^{l+m}(1-x²)^l/dx^{l+m}` evaluated at `x = cos θ`. -/
@[dlmf 14.30.E3]
theorem sphericalHarmonic_rodrigues (l : ℕ) (m : ℤ) (hm : m.natAbs ≤ l) {θ : ℝ} (h0 : 0 < θ)
    (hπ : θ < π) (phi : ℝ) :
    sphericalHarmonic l m θ phi=(-1:ℂ)^((l:ℤ)+m)/(2^l*(l.factorial:ℂ))*Real.sqrt
        ((((l:ℤ)-m).toNat.factorial:ℝ)*(2*l+1)/(4*π*((l:ℤ)+m).toNat.factorial))*exp
        (I*m*phi)*(Real.sin θ:ℂ)^m*iteratedDeriv ((l:ℤ)+m).toNat (fun x : ℝ => (1-x^2:ℂ)^l)
        (Real.cos θ) := by
  have hx : Real.cos θ ∈ Ioo (-1:ℝ) 1 := by
    constructor
    · rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hπ
    · rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hsC : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hcs : (1 - (Real.cos θ:ℂ)^2) = (Real.sin θ:ℂ)^2 := by
    rw [← ofReal_pow, ← ofReal_pow, Real.sin_sq]; push_cast; ring
  have hpow : ∀ k : ℕ, (1 - (Real.cos θ:ℂ)^2)^((k:ℂ)/2) = (Real.sin θ:ℂ)^k := by
    intro k
    rw [hcs, ← ofReal_pow, show ((k:ℂ)/2) = (((k:ℝ)/2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by positivity), ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hs.le,
      show ((2:ℕ):ℝ) * (k/2) = k by push_cast; ring, Real.rpow_natCast, ofReal_pow]
  set S : ℂ := (Real.sin θ : ℂ) with hS
  suffices hF : ferrersP l m (Real.cos θ) = (-1:ℂ)^((l:ℤ)+m)/(2^l*(l.factorial:ℂ)) *
      S^m * iteratedDeriv ((l:ℤ)+m).toNat (fun x : ℝ => (1-x^2:ℂ)^l) (Real.cos θ) by
    rw [sphericalHarmonic_ferrers l m hm h0 hπ, hF]; ring
  rcases le_or_gt 0 m with hm0 | hm0
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k:ℤ) := ⟨m.natAbs, by omega⟩
    rw [show ((l:ℤ)+(k:ℤ)).toNat = k + l by omega, zpow_natCast,
      show ((l:ℤ)+(k:ℤ)) = ((k+l:ℕ):ℤ) by push_cast; ring, zpow_natCast]
    push_cast
    rw [ferrersP_nat_order_rodrigues l k hx, hpow]; ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k:ℤ) := ⟨m.natAbs, by omega⟩
    have hkl : k ≤ l := by simpa using hm
    have hG : ∀ n : ℕ, (l:ℂ) - k + 1 ≠ -n := by
      intro n h
      have : ((l - k + 1 + n : ℕ) : ℂ) = 0 := by push_cast [Nat.cast_sub hkl]; linear_combination h
      exact absurd (Nat.cast_eq_zero.1 this) (by omega)
    push_cast
    rw [ferrersP_negative_integer_order (l:ℂ) k hG hx, ferrersP_nat_order_rodrigues l k hx, hpow,
      show ((l:ℤ)+-(k:ℤ)).toNat = l - k by omega,
      iteratedDeriv_real, iteratedDeriv_real]
    have e1 : (l:ℂ) - k + 1 = ((l - k : ℕ) : ℂ) + 1 := by push_cast [Nat.cast_sub hkl]; ring
    have e2 : (l:ℂ) + k + 1 = ((l + k : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [e1, e2, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial]
    have key := negative_order l k hkl (Real.cos θ)
    have hx2 : ((Real.cos θ:ℂ)^2 - 1)^k = (-1)^k * S^(2*k) := by
      rw [show (Real.cos θ:ℂ)^2 - 1 = -(1 - (Real.cos θ:ℂ)^2) by ring, hcs, neg_pow, pow_mul]
    rw [hx2] at key
    rw [show k + l = l + k by ring]
    have hz1 : (-1:ℂ)^((l:ℤ) + -(k:ℤ)) = (-1)^l * (-1)^k := by
      rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow,
          inv_neg, inv_one]
    rw [hz1, zpow_neg, zpow_natCast]
    have hf1 : ((l+k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hs1 : ((-1:ℂ))^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
    have hs2 : ((-1:ℂ))^l * (-1)^l = 1 := by rw [← mul_pow]; norm_num
    set A := iteratedDeriv (l+k) (fun z : ℂ => (z^2-1)^l) (Real.cos θ)
    set B := iteratedDeriv (l-k) (fun z : ℂ => (z^2-1)^l) (Real.cos θ)
    have hB : B = ((l-k).factorial:ℂ) * ((-1)^k * S^(2*k)) * A / ((l+k).factorial:ℂ) := by
      rw [eq_div_iff hf1, mul_comm]; exact key
    rw [hB, pow_mul]
    field_simp
    linear_combination (0:ℂ) * hs1

/-- The polynomial Ferrers function vanishes at `x = 1` for positive order. -/
theorem ferrersPNat_one (l m : ℕ) : ferrersPNat l m 1 = if m = 0 then 1 else 0 := by
  rcases m with _ | k
  · simp only [ferrersPNat, pow_zero, one_mul, iteratedDeriv_zero, ite_true, ofReal_one]
    rw [legendrePolynomialP, jacobiPolynomialP_one ]
    simp [Nat.cast_ne_zero.mpr l.factorial_ne_zero]
  · simp [ferrersPNat]

/-- DLMF 14.30.4: for `|m| ≤ l`, at the north pole `Y_{l,m}(0, φ) = √((2l+1)/(4π))` if `m = 0` and
`0` otherwise. -/
@[dlmf 14.30.E4]
theorem sphericalHarmonic_north (l : ℕ) (m : ℤ) (hm : m.natAbs ≤ l) (phi : ℝ) :
    sphericalHarmonic l m 0 phi=if m=0 then (Real.sqrt ((2*l+1)/(4*π)):ℂ) else 0 := by
  rw [sphericalHarmonic, ite_eq_right (not_lt.2 hm)]
  simp only [sphericalHarmonicNonneg, Real.cos_zero, ferrersPNat_one, Int.natAbs_eq_zero]
  by_cases h : m = 0
  · subst h
    have : (l.factorial:ℝ)*(2*l+1)/(4*π*l.factorial) = (2*l+1)/(4*π) := by
      have : (0:ℝ) < l.factorial := by positivity
      field_simp
    simp [this]
  · simp [h]

/-- Gamma at `1/2 - s` for natural `s`, in factorial form. -/
theorem Gamma_one_half_sub_nat_mul (s : ℕ) :
    Gamma (1/2 - s) * ((2*s).factorial : ℂ) = (-4:ℂ)^s * s.factorial * Real.sqrt π := by
  induction s with
  | zero => simpa using Complex.Gamma_one_half_eq_sqrt
  | succ s ih =>
    have h1 : Gamma (1/2 - s) = (1/2 - ((s+1:ℕ):ℂ)) * Gamma (1/2 - ((s+1:ℕ):ℂ)) := by
      rw [← Gamma_add_one]
      · push_cast; ring_nf
      · intro h
        have := congrArg Complex.re h
        simp at this
        linarith
    rw [h1] at ih
    rw [show 2*(s+1) = 2*s+1+1 by ring, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast at ih ⊢
    linear_combination (-2*(2*(s:ℂ)+2)) * ih

/-- DLMF 14.30.5: for `|m| ≤ l`, at the equator `Y_{l,m}(π/2, φ) = (-1)^{(l+m)/2} e^{imφ} √((l-m)!
(l+m)! (2l+1)/(4π))/(2^l ((l-m)/2)! ((l+m)/2)!)` when `l + m` is even, and `0` otherwise. -/
@[dlmf 14.30.E5]
theorem sphericalHarmonic_equator (l : ℕ) (m : ℤ) (hm : m.natAbs ≤ l) (phi : ℝ) :
    sphericalHarmonic l m (π/2) phi=if Even ((l:ℤ)+m) then
      (-1:ℂ)^(((l:ℤ)+m)/2)*exp (I*m*phi)
        /(2^l*((((l:ℤ)-m)/2).toNat.factorial:ℂ)*((((l:ℤ)+m)/2).toNat.factorial:ℂ))
        *Real.sqrt ((((l:ℤ)-m).toNat.factorial:ℝ)*((l:ℤ)+m).toNat.factorial*(2*l+1)/(4*π))
      else 0 := by
  rw [sphericalHarmonic_ferrers l m hm (by positivity) (by linarith [Real.pi_pos]) phi,
    Real.cos_pi_div_two, ferrersP_apply_zero]
  split_ifs with he
  · obtain ⟨s, hs⟩ : ∃ s : ℕ, (l:ℤ) + m = 2*s := by
      obtain ⟨t, ht⟩ := he; exact ⟨t.toNat, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r : ℕ, (l:ℤ) - m = 2*r := ⟨((l:ℤ)-m).toNat/2, by omega⟩
    have hl : (l:ℂ) = r + s := by
      have : (l:ℤ) = r + s := by omega
      exact_mod_cast this
    have hmC : (m:ℂ) = s - r := by
      have : m = s - r := by omega
      rw [this]; push_cast; ring
    rw [hs, hr, show (2*(s:ℤ)).toNat = 2*s by omega, show (2*(r:ℤ)).toNat = 2*r by omega,
      show (2*(s:ℤ))/2 = s by omega, show (2*(r:ℤ))/2 = r by omega, Int.toNat_natCast]
    have e1 : ((l:ℂ) - m)/2 + 1 = (r:ℂ) + 1 := by rw [hl, hmC]; ring
    have e2 : (1 - (l:ℂ) - m)/2 = 1/2 - s := by rw [hl, hmC]; ring
    rw [e1, e2, Gamma_nat_eq_factorial]
    have hG := Gamma_one_half_sub_nat_mul s
    have hGne : Gamma (1/2 - s) ≠ 0 := by
      intro h; rw [h, zero_mul] at hG
      have : (Real.sqrt π : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
      simp [this, Nat.factorial_ne_zero] at hG
    have h2 : (2:ℂ)^(m:ℂ) * 2^l = 4^s := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ (by norm_num), hmC, hl,
        show (s:ℂ) - r + (r+s) = ((2*s : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast, pow_mul]
      norm_num
    set A : ℝ := ((2*r).factorial:ℝ)*(2*l+1)/(4*π)
    have hA : 0 ≤ A := by positivity
    have hb : (0:ℝ) < (2*s).factorial := by positivity
    have hsq1 : Real.sqrt (((2*r).factorial:ℝ)*(2*l+1)/(4*π*(2*s).factorial)) =
        Real.sqrt A / Real.sqrt (2*s).factorial := by
      rw [← Real.sqrt_div hA]; congr 1; simp only [A]; field_simp
    have hsq2 : Real.sqrt (((2*r).factorial:ℝ)*(2*s).factorial*(2*l+1)/(4*π)) =
        Real.sqrt A * Real.sqrt ((2*s).factorial) := by
      rw [← Real.sqrt_mul hA]; congr 1; simp only [A]; ring
    rw [hsq1, hsq2]
    have hsb : (Real.sqrt ((2*s).factorial) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hb).ne'
    have hsb2 : (Real.sqrt ((2*s).factorial) : ℂ)^2 = ((2*s).factorial : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hb.le]; push_cast; ring
    simp only [Int.toNat_natCast, zpow_natCast]
    have hpi : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hbC : ((2*s).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hrC : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hsC : (s.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    push_cast
    rw [eq_div_of_mul_eq hbC hG, eq_div_of_mul_eq (pow_ne_zero _ two_ne_zero) h2, ← hsb2,
      show (-4:ℂ)^s = (-1)^s * 4^s by rw [← mul_pow]; norm_num]
    have h4 : (4:ℂ)^s ≠ 0 := pow_ne_zero _ (by norm_num)
    have hm1 : ((-1:ℂ))^s ≠ 0 := by simp
    have hm2 : ((-1:ℂ))^s * (-1)^s = 1 := by rw [← mul_pow]; norm_num
    field_simp
    linear_combination (-(Real.sqrt A:ℂ)) * hm2
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (l:ℤ) + m = 2*j + 1 := by
      have := Int.not_even_iff_odd.1 he
      obtain ⟨t, ht⟩ := this; exact ⟨t.toNat, by omega⟩
    have e2 : (1 - (l:ℂ) - m)/2 = -(j:ℂ) := by
      have : ((l:ℤ):ℂ) + (m:ℂ) = 2*j+1 := by exact_mod_cast hj
      push_cast at this; linear_combination -this/2
    rw [e2, Gamma_neg_nat_eq_zero]; simp

/-- DLMF 14.30.6: `Y_{l,-m}(θ, φ) = (-1)^m conj(Y_{l,m}(θ, φ))` for all integers `m`. -/
@[dlmf 14.30.E6]
theorem sphericalHarmonic_negative_order (l : ℕ) (m : ℤ) (θ phi : ℝ) :
    sphericalHarmonic l (-m) θ phi=(-1:ℂ)^m*star (sphericalHarmonic l m θ phi) := by
  simp only [sphericalHarmonic, Int.natAbs_neg]
  split_ifs
  all_goals simp
  · omega
  · left
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k:ℤ) := ⟨m.natAbs, by omega⟩
    simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k:ℤ) := ⟨m.natAbs, by omega⟩
    simp only [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast]
    rw [← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]
  · obtain rfl : m = 0 := by omega
    simp only [Int.natAbs_zero, zpow_zero, one_mul, sphericalHarmonicNonneg, map_mul,
      Complex.conj_ofReal, ← Complex.exp_conj]
    have := star_ferrersPNat l 0 (Real.cos θ)
    simp only [Complex.star_def] at this
    rw [this]; simp

/-- Parity of the polynomial Ferrers function. -/
theorem ferrersPNat_neg (l m : ℕ) (x : ℝ) :
    ferrersPNat l m (-x) = (-1)^(l+m) * ferrersPNat l m x := by
  have hP : legendrePolynomialP l = fun z => (-1:ℂ)^l * legendrePolynomialP l (-z) := by
    funext z
    have h := jacobi_reflection (α := 0) (β := 0) (by norm_num) (by norm_num) l (-z)
    rw [neg_neg] at h
    change jacobiPolynomialP 0 0 l z = (-1)^l * jacobiPolynomialP 0 0 l (-z)
    rw [h]
  have hD : iteratedDeriv m (legendrePolynomialP l) (-(x:ℂ)) =
      (-1:ℂ)^(l+m) * iteratedDeriv m (legendrePolynomialP l) (x:ℂ) := by
    conv_lhs => rw [hP]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_neg, neg_neg, smul_eq_mul]
    ring
  simp only [ferrersPNat, ofReal_neg, hD, neg_sq]
  ring

/-- DLMF 14.30.7: `Y_{l,m}(π-θ, φ+π) = (-1)^l Y_{l,m}(θ, φ)`. -/
@[dlmf 14.30.E7]
theorem sphericalHarmonic_parity (l : ℕ) (m : ℤ) (θ phi : ℝ) :
    sphericalHarmonic l m (π-θ) (phi+π)=(-1)^l*sphericalHarmonic l m θ phi := by
  have hY : ∀ k : ℕ, sphericalHarmonicNonneg l k (π-θ) (phi+π) =
      (-1)^l * sphericalHarmonicNonneg l k θ phi := by
    intro k
    simp only [sphericalHarmonicNonneg, Real.cos_pi_sub, ferrersPNat_neg]
    have he : exp (I*k*((phi+π:ℝ):ℂ)) = (-1)^k * exp (I*k*phi) := by
      push_cast
      rw [show I*k*(phi+π) = I*k*phi + k*(π*I) by ring, exp_add, Complex.exp_nat_mul,
        Complex.exp_pi_mul_I]; ring
    rw [he]
    have : ((-1:ℂ))^(l+k)*(-1)^k = (-1)^l := by
      rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (Real.sqrt (((l-k).factorial:ℝ)*(2*l+1)/(4*π*(l+k).factorial)) *
      exp (I*k*phi) * ferrersPNat l k (Real.cos θ) : ℂ) * this
  simp only [sphericalHarmonic]
  split_ifs
  · simp
  · rw [hY, star_mul', star_pow, star_neg, star_one]; ring
  · rw [hY]

end DLMF.Legendre
