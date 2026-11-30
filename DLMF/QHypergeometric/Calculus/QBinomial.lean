/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.QSeries.Basic.Calculus
public import DLMF.QSeries.Basic.Pochhammer
public import Mathlib.Analysis.CStarAlgebra.Classes
import DLMF.QSeries.Saalschutz
import Mathlib.NumberTheory.ModularForms.Discriminant
import DLMF.QSeries.QExponential
import DLMF.QSeries.QBinomial
import DLMF.QSeries.Pochhammer
import DLMF.QHypergeometric.Basic.ShiftedFactorials
import DLMF.QSeries.Basic.SeriesProperties
import DLMF.QSeries.Basic.CalculusProperties
import DLMF.QSeries.Basic.PochhammerProperties
import Mathlib.Analysis.Convex.Contractible

/-!
# Gaussian coefficients and the q-binomial series (DLMF 17.2.6–17.2.40)

The integer-upper Gaussian coefficient `qBinomialInt`, the modular transformation of the
negative q-product, and the identities and series for Gaussian polynomials. The finite
bridges reuse the proved q-Pochhammer reversal and Mathlib integer-power laws; phase
cancellation is valid at every stated natural or integer index. The modular formula uses
Mathlib's Dedekind eta S-transformation, including its principal square-root phase.

## Main results

* `qPochhammer_negative_modular`: 17.2.6.
* `qBinom_ratio`, `qBinomialInt_negative`, `qBinom_pascal_second`: 17.2.27, 17.2.30, 17.2.32.
* `qBinom_fixed_lower_limit`, `qBinom_two_growing_indices`: the limits 17.2.33–17.2.34.
* `q_binomial_series`, `q_binomial_base_square`, `q_binomial_alternating_even`:
  17.2.38–17.2.40.
-/

public noncomputable section
open Complex Filter Finset Set MeasureTheory Asymptotics
open scoped Real Topology
namespace DLMF.QHypergeometric

open DLMF.QSeries

/-- Integer-upper Gaussian coefficient, extending the existing natural-upper polynomial. -/
@[expose]
def qBinomialInt (q : ℂ) (n : ℤ) (m : ℕ) : ℂ :=
  qPochhammer (q^(n-(m:ℤ)+1)) q m/qPochhammer q q m

/-- The defining formula of `qBinomialInt`. -/
theorem qBinomialInt_def (q : ℂ) (n : ℤ) (m : ℕ) :
    qBinomialInt q n m = qPochhammer (q^(n-(m:ℤ)+1)) q m/qPochhammer q q m := rfl

/-- The principal complex square root on the positive imaginary axis separates its phase. -/
private lemma qModular_sqrt_imag {y : ℝ} (hy : 0 < y) :
    Complex.sqrt (I*(y:ℂ)) = Complex.sqrt I * (Real.sqrt y : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_I]
  simp only [mul_re, mul_im, Complex.I_re, Complex.I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
    mul_zero, sub_zero, zero_add, norm_mul, norm_I, Complex.norm_real,
    Real.norm_of_nonneg hy.le, ite_eq_left hy.le, add_zero, sub_zero, one_mul]
  rw [Real.sqrt_div hy.le]
  have hs : (Real.sqrt (2:ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  rw [Real.sqrt_inv]
  push_cast
  field_simp

/-- The Dedekind eta product at an imaginary argument is a q-Pochhammer product. -/
private lemma qModular_eta_exp (t : ℝ) :
    ModularForm.eta (I*(t:ℂ)/(2*π)) =
      Complex.exp (-(t:ℂ)/24)*qPochhammerInf (Complex.exp (-(t:ℂ))) (Complex.exp (-(t:ℂ))) := by
  unfold ModularForm.eta Function.Periodic.qParam
  have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have he : 2*π*I*(I*(t:ℂ)/(2*π)) = -(t:ℂ) := by field_simp; simp [I_sq]
  rw [he]
  congr 1
  unfold qPochhammerInf
  apply tprod_congr
  intro n
  rw [ModularForm.eta_q_eq_pow, he, pow_succ']

/-- Mathlib's eta S-transformation on the imaginary axis has a positive real square-root factor. -/
private lemma qModular_eta_imag_inv {y : ℝ} (hy : 0 < y) :
    ModularForm.eta (I/(y:ℂ)) = (Real.sqrt y : ℂ)*ModularForm.eta (I*(y:ℂ)) := by
  have h := ModularForm.eta_comp_eq_csqrt_I_inv
    (by simpa using hy : I*(y:ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet)
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  have he : -1/(I*(y:ℂ)) = I/(y:ℂ) := by field_simp; simp [I_sq,div_eq_mul_inv]
  rw [he,qModular_sqrt_imag hy] at h
  have hs : Complex.sqrt I ≠ 0 := by simp [Complex.sqrt]
  simpa only [←mul_assoc,inv_mul_cancel₀ hs,one_mul] using h

/-- A negative real exponential has complex norm less than one. -/
private lemma qModular_norm_exp_neg {t : ℝ} (ht : 0<t) : ‖Complex.exp (-(t:ℂ))‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  simpa using neg_lt_zero.mpr ht

/-- The factors of a q-Pochhammer product are multipliable inside the unit disk. -/
private lemma qModular_multipliable (a q : ℂ) (hq : ‖q‖<1) :
    Multipliable (fun n : ℕ => 1-a*q^n) := by
  simpa only [sub_eq_add_neg] using
    multipliable_one_add_of_summable (f := fun n : ℕ => -(a*q^n))
      (by simpa only [norm_neg,norm_mul,norm_pow] using
        (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖)

/-- Multiplying the positive and negative q-products doubles their exponents. -/
private lemma qModular_negative_split {q : ℂ} (hq : ‖q‖<1) :
    qPochhammerInf (-q) q*qPochhammerInf q q = qPochhammerInf (q^2) (q^2) := by
  unfold qPochhammerInf
  rw [← (qModular_multipliable (-q) q hq).tprod_mul (qModular_multipliable q q hq)]
  apply tprod_congr
  intro n
  rw [pow_right_comm q 2 n]
  ring

/-- The even and odd factors split a q-product into two products with squared base. -/
private lemma qModular_positive_split {q : ℂ} (hq : ‖q‖<1) :
    qPochhammerInf q q = qPochhammerInf q (q^2)*qPochhammerInf (q^2) (q^2) := by
  unfold qPochhammerInf
  have hq2 : ‖q^2‖ < 1 := by
    simpa only [norm_pow] using
      pow_lt_one₀ (norm_nonneg q) hq (by norm_num : (2:ℕ)≠0)
  have he : Multipliable (fun k : ℕ => 1-q*q^(2*k)) := by
    simpa only [pow_mul] using qModular_multipliable q (q^2) hq2
  have ho : Multipliable (fun k : ℕ => 1-q*q^(2*k+1)) := by
    convert qModular_multipliable (q^2) (q^2) hq2 using 1
    funext k
    rw [pow_succ,pow_mul]
    ring
  have h := tprod_even_mul_odd (f := fun n : ℕ => 1-q*q^n) he ho
  rw [← h]
  congr 1
  · apply tprod_congr
    intro n
    rw [pow_mul]
  · apply tprod_congr
    intro n
    rw [pow_succ,pow_mul]
    ring

/-- The modular transformation of `(-e^(-t);e^(-t))_∞` for `t > 0`, relating it to a product in
the base `e^(-4π²/t)` (DLMF 17.2.E6, second relation). -/
@[dlmf 17.2.E6_2]
theorem qPochhammer_negative_modular {t : ℝ} (ht : 0<t) :
    qPochhammerInf (-Complex.exp (-(t:ℂ))) (Complex.exp (-(t:ℂ)))=
      (Real.sqrt 2:ℂ)⁻¹*Complex.exp ((π:ℂ)^2/(12*t)+t/24)*
        qPochhammerInf (Complex.exp (-2*(π:ℂ)^2/t)) (Complex.exp (-4*(π:ℂ)^2/t)) := by
  let r : ℝ := 2*π^2/t
  have hr : 0<r := by dsimp [r]; positivity
  have hpi : (π:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ht0 : (t:ℂ)≠0 := ofReal_ne_zero.mpr ht.ne'
  have hc1 : I/((t/(2*π):ℝ):ℂ) = I*((2*r:ℝ):ℂ)/(2*π) := by
    dsimp [r]; push_cast; field_simp
  have hc2 : I/((t/π:ℝ):ℂ) = I*(r:ℂ)/(2*π) := by
    dsimp [r]; push_cast; field_simp
  have hc3 : I*((t/π:ℝ):ℂ) = I*((2*t:ℝ):ℂ)/(2*π) := by
    push_cast; field_simp
  have hc4 : I*((t/(2*π):ℝ):ℂ) = I*(t:ℂ)/(2*π) := by push_cast; ring
  have h1 := qModular_eta_imag_inv (y := t/(2*π)) (by positivity)
  have h2 := qModular_eta_imag_inv (y := t/π) (by positivity)
  rw [hc1,hc4,qModular_eta_exp,qModular_eta_exp] at h1
  rw [hc2,hc3,qModular_eta_exp,qModular_eta_exp] at h2
  have hs : Real.sqrt (t/π) = Real.sqrt 2*Real.sqrt (t/(2*π)) := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]; congr 1; field_simp
  rw [hs] at h2
  let q := Complex.exp (-(t:ℂ))
  let p := Complex.exp (-(r:ℂ))
  have hqt : Complex.exp (-((2*t:ℝ):ℂ)) = q^2 := by
    dsimp [q]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hpr : Complex.exp (-((2*r:ℝ):ℂ)) = p^2 := by
    dsimp [p]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [hpr] at h1
  rw [hqt] at h2
  have hneg := qModular_negative_split (qModular_norm_exp_neg ht)
  have hpos := qModular_positive_split (qModular_norm_exp_neg hr)
  change qPochhammerInf (-q) q*qPochhammerInf q q = qPochhammerInf (q^2) (q^2) at hneg
  change qPochhammerInf p p = qPochhammerInf p (p^2)*qPochhammerInf (p^2) (p^2) at hpos
  rw [←hneg,hpos] at h2
  have he1 : Complex.exp (-((2*r:ℝ):ℂ)/24) = Complex.exp (-(r:ℂ)/24)^2 := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have he2 : Complex.exp (-((2*t:ℝ):ℂ)/24) = Complex.exp (-(t:ℂ)/24)^2 := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [he1] at h1
  rw [he2,ofReal_mul] at h2
  have hA : qPochhammerInf q q ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one (qModular_norm_exp_neg ht) (qModular_norm_exp_neg ht)
  have ha : (Real.sqrt (t/(2*π)):ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (div_pos ht (mul_pos (by norm_num) Real.pi_pos))).ne'
  have H : (Real.sqrt 2:ℂ)*Complex.exp (-(r:ℂ)/24)*Complex.exp (-(t:ℂ)/24)*qPochhammerInf (-q) q =
      qPochhammerInf p (p^2) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha (exp_ne_zero (-(t:ℂ)/24))) hA)
    linear_combination qPochhammerInf p (p^2)*h1-Complex.exp (-(r:ℂ)/24)*h2
  have hs2 : (Real.sqrt 2:ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  have hex : Complex.exp ((π:ℂ)^2/(12*t)+t/24) =
      (Complex.exp (-(r:ℂ)/24)*Complex.exp (-(t:ℂ)/24))⁻¹ := by
    rw [← exp_add,← exp_neg]; congr 1; dsimp [r]; push_cast; field_simp; ring
  have hp1 : Complex.exp (-2*(π:ℂ)^2/t) = p := by
    dsimp [p,r]; congr 1; push_cast; ring
  have hp2 : Complex.exp (-4*(π:ℂ)^2/t) = p^2 := by
    rw [←hpr]; dsimp [p,r]; congr 1; push_cast; ring
  rw [hp1,hp2,hex]
  change qPochhammerInf (-q) q = _
  apply mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero hs2 (exp_ne_zero (-(r:ℂ)/24))) (exp_ne_zero (-(t:ℂ)/24)))
  rw [H]
  field_simp

/-- The Gaussian binomial coefficient as a ratio of q-factorials: `[n,m]_q = (q;q)_n/((q;q)_m
(q;q)_(n-m))` (DLMF 17.2.E27). -/
@[dlmf 17.2.E27]
theorem qBinom_ratio {q : ℂ} (hq : ‖q‖<1) {m n : ℕ} (hm : m≤n) :
    qBinom q n m=qPochhammer q q n/(qPochhammer q q m*qPochhammer q q (n-m)) := by
  have h := qBinom_mul_qPochhammer q m (n-m)
  rw [Nat.add_sub_of_le hm] at h
  apply (eq_div_iff (mul_ne_zero (qPochhammer_self_ne_zero hq m)
    (qPochhammer_self_ne_zero hq (n-m)))).2
  simpa [mul_assoc] using h

/-- The Gaussian binomial coefficient in terms of `(q^(-n);q)_m`, the form used in terminating
series (DLMF 17.2.E27). -/
@[dlmf 17.2.E27]
theorem qBinom_terminating_ratio {q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) {m n : ℕ} (hm : m≤n) :
    qBinom q n m=qPochhammer (q^(-(n:ℤ))) q m*(-1:ℂ)^m*
      q^((n:ℤ)*m-(m.choose 2:ℤ))/qPochhammer q q m := by
  have hB := qBinom_eq hq m (n-m)
  rw [Nat.add_sub_of_le hm] at hB
  rw [hB,qPochhammer_reverse (a := q^(-(n:ℤ))) (zpow_ne_zero _ hq0) hq0]
  have harg : q^(1-(m:ℤ))/q^(-(n:ℤ))=q*q^(n-m) := by
    rw [← zpow_sub₀ hq0,show (1-(m:ℤ))-(-(n:ℤ))=((n-m+1:ℕ):ℤ) by omega,zpow_natCast,pow_succ]
    ring
  rw [harg]
  have hs : (-1:ℂ)^m*(-1:ℂ)^m=1 := by rw [← mul_pow]; norm_num
  have hp : (q^(-(n:ℤ)))^m*q^(m.choose 2)*q^((n:ℤ)*m-(m.choose 2:ℤ))=1 := by
    calc
      _ = q^((-(n:ℤ))*(m:ℤ)+(m.choose 2:ℤ)+((n:ℤ)*m-(m.choose 2:ℤ))) := by
        simp only [zpow_add₀ hq0,zpow_mul,zpow_natCast]
      _ = 1 := by rw [show (-(n:ℤ))*(m:ℤ)+(m.choose 2:ℤ)+((n:ℤ)*m-(m.choose 2:ℤ))=0
                    by ring, zpow_zero]
  have hf : (-q^(-(n:ℤ)))^m*q^(m.choose 2)*(-1:ℂ)^m*q^((n:ℤ)*m-(m.choose 2:ℤ))=1 := by
    rw [neg_pow]
    calc
      _ = ((-1:ℂ)^m*(-1:ℂ)^m)*((q^(-(n:ℤ)))^m*q^(m.choose 2)*q^((n:ℤ)*m-(m.choose 2:ℤ))) := by ring
      _ = 1 := by rw [hs,hp]; norm_num
  linear_combination (norm := ring_nf) -(qPochhammer (q*q^(n-m)) q m/qPochhammer q q m)*hf

/-- At natural upper index the integer-indexed q-binomial coefficient agrees with the Gaussian
polynomial. -/
theorem qBinomialInt_nat {q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) (n m : ℕ) :
    qBinomialInt q n m=qBinom q n m := by
  unfold qBinomialInt
  by_cases hm : m≤n
  · rw [show (n:ℤ)-(m:ℤ)+1=((n-m+1:ℕ):ℤ) by omega,zpow_natCast]
    simpa [Nat.add_sub_of_le hm,pow_succ,mul_comm] using (qBinom_eq hq m (n-m)).symm
  · have hmn : n<m := by omega
    rw [qBinom_eq_zero_of_lt q hmn]
    rw [show (n:ℤ)-(m:ℤ)+1= -((m-n-1:ℕ):ℤ) by omega]
    rw [zpow_neg,zpow_natCast,qPochhammer_recip_pow_eq_zero hq0 (by omega : m-n-1<m),zero_div]

/-- The q-binomial coefficient with negative upper index `-n` in terms of `[m+n-1,m]_q` (DLMF
17.2.E30). -/
@[dlmf 17.2.E30]
theorem qBinomialInt_negative {q : ℂ} (hq0 : q≠0) (hq : ‖q‖<1) {n : ℕ} (hn : 0<n) (m : ℕ) :
    qBinomialInt q (-(n:ℤ)) m=qBinom q (m+n-1) m*(-1:ℂ)^m*
      q^(-(m:ℤ)*n-(m.choose 2:ℤ)) := by
  let N := m+n-1
  have hmN : m≤N := by dsimp [N]; omega
  have hN : (N:ℤ)=(m:ℤ)+(n:ℤ)-1 := by dsimp [N]; omega
  unfold qBinomialInt
  rw [show -(n:ℤ)-(m:ℤ)+1= -(N:ℤ) by omega]
  rw [qBinom_terminating_ratio hq0 hq hmN]
  have hs : (-1:ℂ)^m*(-1:ℂ)^m=1 := by rw [← mul_pow]; norm_num
  have htri : (m.choose 2:ℤ)*2=(m:ℤ)*((m:ℤ)-1) := by
    have h := DLMF.QSeries.TripleProduct.tri_mul_two (m:ℤ)
    have ht : DLMF.QSeries.TripleProduct.tri (m:ℤ)=(m.choose 2:ℤ) := by
      simpa using (DLMF.QSeries.TripleProduct.tri_sub_cast m 0).symm
    rw [ht] at h
    exact h
  have hexp : ((N:ℤ)*m-(m.choose 2:ℤ))+(-(m:ℤ)*n-(m.choose 2:ℤ))=0 := by
    rw [hN]
    nlinarith
  have hf : (-1:ℂ)^m*q^((N:ℤ)*m-(m.choose 2:ℤ))*(-1:ℂ)^m*q^(-(m:ℤ)*n-(m.choose 2:ℤ))=1 := by
    calc
      _ = ((-1:ℂ)^m*(-1:ℂ)^m)*(q^((N:ℤ)*m-(m.choose 2:ℤ))*q^(-(m:ℤ)*n-(m.choose 2:ℤ))) := by ring
      _ = 1 := by rw [hs,← zpow_add₀ hq0,hexp,zpow_zero]; norm_num
  linear_combination (norm := ring_nf) -(qPochhammer (q^(-(N:ℤ))) q m/qPochhammer q q m)*hf

/-- The second q-Pascal recurrence `[n+m+1,m+1]_q = [n+m,m+1]_q + q^n [n+m,m]_q` (DLMF 17.2.E32). -/
@[dlmf 17.2.E32]
theorem qBinom_pascal_second (q : ℂ) (n m : ℕ) :
    qBinom q (n+m+1) (m+1)=qBinom q (n+m) (m+1)+q^n*qBinom q (n+m) m := by
  simpa using DLMF.QSeries.qBinom_succ_succ' q (n+m) m

/-- For `|q| < 1` and fixed `m`, the Gaussian binomial `[n,m]_q` tends to `1/(q;q)_m` as `n → ∞`
(DLMF 17.2.E33). -/
@[dlmf 17.2.E33]
theorem qBinom_fixed_lower_limit {q : ℂ} (hq : ‖q‖<1) (m : ℕ) :
    Tendsto (fun n : ℕ => qBinom q n m) atTop (𝓝 (qPochhammer q q m)⁻¹) := by
  apply (tendsto_add_atTop_iff_nat m).1
  have hp := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul q
  have hc := (continuous_qPochhammer q m).continuousAt.tendsto.comp hp
  have h := hc.div_const (qPochhammer q q m)
  simp only [mul_zero,qPochhammer_zero_param,one_div] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simpa only [Function.comp_apply,Nat.add_comm n m] using (qBinom_eq hq m n).symm

/-- Both Gaussian indices tend to infinity; s>0 is necessary (s=0 gives a different fixed-index
limit). -/
@[dlmf 17.2.E34]
theorem qBinom_two_growing_indices {q : ℂ} (hq : ‖q‖<1) {r s : ℕ} (hs : 0<s) (hrs : s<r)
    (u t : ℕ) : Tendsto (fun n : ℕ => qBinom q (r*n+u) (s*n+t)) atTop
      (𝓝 (qPochhammerInf q q)⁻¹) := by
  have hP := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have htop : Tendsto (fun n : ℕ => r*n+u) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by nlinarith⟩
  have hbot : Tendsto (fun n : ℕ => s*n+t) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by nlinarith⟩
  have hdiff : Tendsto (fun n : ℕ => (r*n+u)-(s*n+t)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b+t, fun n hn => by
      have : b+(s*n+t)≤r*n+u := by nlinarith
      omega⟩
  have hlim := ((tendsto_qPochhammer (w := q) hq).comp htop).div
    (((tendsto_qPochhammer (w := q) hq).comp hbot).mul
        ((tendsto_qPochhammer (w := q) hq).comp hdiff))
    (mul_ne_zero hP hP)
  have hval : qPochhammerInf q q/(qPochhammerInf q q*qPochhammerInf q q)=
      (qPochhammerInf q q)⁻¹ := by field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop t] with n hn
  exact (qBinom_ratio hq (by nlinarith : s*n+t≤r*n+u)).symm

-- DLMF 17.2.E36 is Mathlib `add_pow` specialized to -z and 1; see MathlibCoverage.

/-- The q-binomial series `∑_n [n+m,n]_q z^n = 1/(z;q)_(m+1)` for `|z| < 1` (DLMF 17.2.E38). -/
@[dlmf 17.2.E38]
theorem q_binomial_series {q z : ℂ} (hq : ‖q‖<1) (hz : ‖z‖<1) (m : ℕ) :
    HasSum (fun n : ℕ => qBinom q (n+m) n*z^n) (qPochhammer z q (m+1))⁻¹ := by
  have hs := (summable_q_binomial_series (a := q*q^m) hq hz).hasSum
  rw [← q_binomial_theorem hq hz] at hs
  have hshift := qPochhammerInf_mul_qPochhammer (a := z) hq (m+1)
  have hi := qPochhammerInf_ne_zero_of_norm_lt_one hz hq
  have htail := qPochhammerInf_shift_ne_zero hq
    (fun j => one_sub_mul_pow_ne_zero_of_norm hz hq j) (m+1)
  have hprod := qPochhammer_ne_zero_of_factors hq
    (fun j => one_sub_mul_pow_ne_zero_of_norm hz hq j) (m+1)
  have hv : qPochhammerInf ((q*q^m)*z) q/qPochhammerInf z q=
      (qPochhammer z q (m+1))⁻¹ := by
    rw [show (q*q^m)*z=z*q^(m+1) by rw [pow_succ]; ring]
    rw [hshift]
    field_simp
  rw [hv] at hs
  simpa [qBinom_eq hq] using hs

/-- The Jackson integral to `q^{-n}` as a tail sum of the bilateral series. -/
lemma jacksonIntegral_zpow_neg {q : ℂ} (hq0 : q≠0) (f : ℂ → ℂ) (n : ℕ) :
    jacksonIntegral q (q^(-(n:ℤ))) f=(1-q)*∑' k : ℤ,
      (if -(n:ℤ)≤k then q^k*f (q^k) else 0) := by
  unfold jacksonIntegral
  have hinj : Function.Injective (fun j : ℕ => (j:ℤ)-n) := fun i j h => by simpa using h
  rw [← hinj.tsum_eq]
  · rw [mul_comm (q^(-(n:ℤ))),mul_assoc,← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro j
    simp only [show -(n:ℤ)≤(j:ℤ)-n by omega,ite_true]
    have e : q^(-(n:ℤ))*q^j=q^((j:ℤ)-n) := by
      rw [← zpow_natCast q j,← zpow_add₀ hq0]; congr 1; ring
    rw [← e]
    ring
  · intro k hk
    simp only [Function.mem_support,ne_eq,ite_eq_right_iff,not_forall] at hk
    obtain ⟨hk,_⟩ := hk
    exact ⟨(k+n).toNat,by simp; omega⟩

/-- A finite Jackson sum to `q^{-n}` split into its negative part and a positive partial sum. -/
lemma jackson_finite_sum_split {q : ℂ} (hq0 : q≠0) (f : ℂ → ℂ) (n M : ℕ) :
    q^(-(n:ℤ))*(1-q)*∑ j∈range (n+M), f (q^(-(n:ℤ))*q^j)*q^j=
      (1-q)*((∑ i∈range n, q^(-(i:ℤ)-1)*f (q^(-(i:ℤ)-1)))+∑ j∈range M, q^j*f (q^j)) := by
  have e : ∀ j : ℕ, q^(-(n:ℤ))*q^j=q^((j:ℤ)-n) := fun j => by
    rw [← zpow_natCast q j,← zpow_add₀ hq0]; congr 1; ring
  have e2 : ∀ j : ℕ, q^(-(n:ℤ))*(f (q^(-(n:ℤ))*q^j)*q^j)=q^((j:ℤ)-n)*f (q^((j:ℤ)-n)) := by
    intro j; rw [← e j]; ring
  rw [mul_comm (q^(-(n:ℤ))),mul_assoc,mul_sum,sum_congr rfl (fun j _ => e2 j)]
  congr 1
  rw [sum_range_add]
  congr 1
  · rw [← sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    have hin : i<n := mem_range.mp hi
    have : ((n-1-i:ℕ):ℤ)-n= -(i:ℤ)-1 := by omega
    rw [this]
  · apply sum_congr rfl
    intro j _
    have : ((n+j:ℕ):ℤ)-n=(j:ℤ) := by push_cast; ring
    rw [this,zpow_natCast]

/-- The coefficient in the finite-difference form of the iterated q-derivative. -/
@[expose]
noncomputable def qFiniteDiffCoeff (q : ℂ) (n j : ℕ) : ℂ :=
  q^(-(n:ℤ)*j+((j+1).choose 2:ℤ))*(-1:ℂ)^j*qBinom q n j

/-- The defining formula of `qFiniteDiffCoeff`. -/
theorem qFiniteDiffCoeff_def (q : ℂ) (n j : ℕ) :
    qFiniteDiffCoeff q n j = q^(-(n:ℤ)*j+((j+1).choose 2:ℤ))*(-1:ℂ)^j*qBinom q n j := rfl

/-- The q-Pascal step for the finite-difference coefficients. -/
private lemma qFiniteDiffCoeff_succ_succ {q : ℂ} (hq0 : q≠0) (n j : ℕ) :
    qFiniteDiffCoeff q (n+1) (j+1)=-(q^(-(n:ℤ))*qFiniteDiffCoeff q n j)+qFiniteDiffCoeff
        q n (j+1) := by
  simp only [qFiniteDiffCoeff,qBinom_succ_succ]
  have h1 : q^(-((n+1:ℕ):ℤ)*((j+1:ℕ):ℤ)+((j+1+1).choose 2:ℤ))=
      q^(-(n:ℤ))*q^(-(n:ℤ)*j+((j+1).choose 2:ℤ)) := by
    rw [← zpow_add₀ hq0]; congr 1
    rw [Nat.choose_succ_succ' (j+1),Nat.choose_one_right]; push_cast; ring
  have h2 : q^(-((n+1:ℕ):ℤ)*((j+1:ℕ):ℤ)+((j+1+1).choose 2:ℤ))*q^(j+1)=
      q^(-(n:ℤ)*((j+1:ℕ):ℤ)+((j+1+1).choose 2:ℤ)) := by
    rw [← zpow_natCast q (j+1),← zpow_add₀ hq0]; congr 1; push_cast; ring
  rw [← h2,h1,pow_succ]
  ring

/-- The coefficient recursion behind 17.2.E42. -/
lemma sum_qFiniteDiffCoeff_succ {q : ℂ} (hq0 : q≠0) (F : ℕ → ℂ) (n : ℕ) :
    ∑ j∈range (n+1+1), qFiniteDiffCoeff q (n+1) j*F j=
      ∑ j∈range (n+1), qFiniteDiffCoeff q n j*F j-
        q^(-(n:ℤ))*∑ j∈range (n+1), qFiniteDiffCoeff q n j*F (j+1) := by
  have h0 : ∀ m : ℕ, qFiniteDiffCoeff q m 0=1 := fun m => by simp [qFiniteDiffCoeff]
  have hl : qFiniteDiffCoeff q n (n+1)=0 := by
    simp [qFiniteDiffCoeff,qBinom_eq_zero_of_lt q (Nat.lt_succ_self n)]
  rw [sum_range_succ',sum_congr rfl (fun j _ => by rw [qFiniteDiffCoeff_succ_succ hq0 n j]),h0]
  have e : ∑ j∈range (n+1), qFiniteDiffCoeff q n j*F j=
      ∑ j∈range (n+1), qFiniteDiffCoeff q n (j+1)*F (j+1)+1*F 0 := by
    rw [← h0 n,← sum_range_succ' (fun j => qFiniteDiffCoeff q n j*F j),
      sum_range_succ (fun k => qFiniteDiffCoeff q n k*F k) (n+1),hl]
    ring
  rw [e,mul_sum,← sub_add_eq_add_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

/-- Symmetry of the Gaussian polynomial `[n,k]=[n,n-k]`, for every `q`. -/
theorem qBinom_add_symm (q : ℂ) (k m : ℕ) : qBinom q (k+m) k=qBinom q (k+m) m := by
  induction h : k+m generalizing k m with
  | zero => obtain ⟨rfl,rfl⟩ : k=0 ∧ m=0 := by omega
            rfl
  | succ n ih =>
    rcases k with _ | k
    · simp only [Nat.zero_add] at h; subst h; simp
    rcases m with _ | m
    · obtain rfl : k=n := by omega
      simp
    have h1 := ih k (m+1) (by omega)
    have h2 := ih (k+1) m (by omega)
    rw [qBinom_succ_succ,h1,h2,qBinom_succ_succ',show n-m=k+1 by omega]

/-- Gaussian polynomials are entire functions of the base. -/
private lemma differentiable_qBinom (n k : ℕ) : Differentiable ℂ (fun q : ℂ => qBinom q n k) := by
  induction n generalizing k with
  | zero => cases k <;> exact differentiable_const _
  | succ n ih =>
    cases k with
    | zero => exact differentiable_const _
    | succ k =>
      simp only [qBinom_succ_succ]
      exact (ih k).add ((differentiable_id.pow _).mul (ih (k+1)))

/-- An identity between entire functions of `q` that holds for `‖q‖<1` holds for all `q`. -/
private lemma eq_of_differentiable_of_eq_on_ball {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g)
    (h : ∀ q : ℂ, ‖q‖<1 → f q=g q) (q : ℂ) : f q=g q := by
  have hfg : AnalyticOnNhd ℂ (f-g) univ := fun z _ => (hf.sub hg).analyticAt z
  have hev : (f-g)=ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with z hz
    simp [h z (by simpa using hz)]
  have := hfg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) hev
    (mem_univ q)
  simpa [sub_eq_zero] using this

/-- The absorption identity `(1-q^{j+1})[m+1,j+1]=(1-q^{m+1})[m,j]`, for every `q`. -/
theorem one_sub_pow_mul_qBinom_succ (q : ℂ) (m j : ℕ) :
    (1-q^(j+1))*qBinom q (m+1) (j+1)=(1-q^(m+1))*qBinom q m j := by
  rcases lt_or_ge m j with hjm | hjm
  · rw [qBinom_eq_zero_of_lt q (by omega : m+1<j+1),qBinom_eq_zero_of_lt q hjm]; ring
  apply eq_of_differentiable_of_eq_on_ball (f := fun q => (1-q^(j+1))*qBinom q (m+1) (j+1))
    (g := fun q => (1-q^(m+1))*qBinom q m j)
  · exact (by fun_prop : Differentiable ℂ fun q : ℂ => 1-q^(j+1)).mul (differentiable_qBinom _ _)
  · exact (by fun_prop : Differentiable ℂ fun q : ℂ => 1-q^(m+1)).mul (differentiable_qBinom _ _)
  intro q hq
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hjm
  have h1 := qBinom_mul_qPochhammer q (j+1) l
  have h2 := qBinom_mul_qPochhammer q j l
  have hj := qPochhammer_self_ne_zero hq j
  have hl := qPochhammer_self_ne_zero hq l
  rw [show j+1+l=j+l+1 by ring,qPochhammer_succ q q j,qPochhammer_succ q q (j+l)] at h1
  apply mul_right_cancel₀ (mul_ne_zero hj hl)
  rw [show j+l+1=j+1+l by ring] at h1 ⊢
  rw [show j+1+l=j+l+1 by ring] at h1 ⊢
  rw [← h2] at h1
  rw [show q^(j+1)=q*q^j by ring,show q^(j+l+1)=q*q^(j+l) by ring]
  linear_combination h1

/-- The alternating Gaussian sum `T_m=∑(-1)^j[m,j]`. -/
private lemma alternating_sum_qBinom_add_two (q : ℂ) (m : ℕ) :
    ∑ j∈range (m+2+1), (-1:ℂ)^j*qBinom q (m+2) j=
      (1-q^(m+1))*∑ j∈range (m+1), (-1:ℂ)^j*qBinom q m j := by
  have hc : ∀ j : ℕ, qBinom q (m+2) (j+1)=qBinom q (m+1) (j+1)+qBinom q (m+1) j-
      (1-q^(m+1))*qBinom q m j := by
    intro j
    rw [← one_sub_pow_mul_qBinom_succ q m j,qBinom_succ_succ]
    ring
  rw [sum_range_succ',sum_congr rfl (fun j _ => by rw [hc j])]
  have e1 : ∑ j∈range (m+2), (-1:ℂ)^(j+1)*qBinom q (m+1) (j+1)=
      ∑ j∈range (m+1+1), (-1:ℂ)^j*qBinom q (m+1) j-1 := by
    rw [sum_range_succ' (fun j => (-1:ℂ)^j*qBinom q (m+1) j),sum_range_succ,
      qBinom_eq_zero_of_lt q (by omega : m+1<m+1+1)]
    simp
  have e2 : ∑ j∈range (m+2), (-1:ℂ)^(j+1)*qBinom q (m+1) j=
      -∑ j∈range (m+1+1), (-1:ℂ)^j*qBinom q (m+1) j := by
    rw [← sum_neg_distrib]; apply sum_congr rfl; intro j _; ring
  have e3 : ∑ j∈range (m+2), (-1:ℂ)^(j+1)*((1-q^(m+1))*qBinom q m j)=
      -((1-q^(m+1))*∑ j∈range (m+1), (-1:ℂ)^j*qBinom q m j) := by
    rw [sum_range_succ,qBinom_eq_zero_of_lt q (by omega : m<m+1),mul_sum,← sum_neg_distrib]
    simp only [mul_zero,add_zero]
    apply sum_congr rfl; intro j _; ring
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [e1,e2,e3]
  simp only [qBinom_zero_right,pow_zero,one_mul]
  ring

/-- The sum `∑_j [n,j]_(q²) q^j = (-q;q)_n` (DLMF 17.2.E39). -/
@[dlmf 17.2.E39]
theorem q_binomial_base_square (q : ℂ) (n : ℕ) :
    ∑ j∈range (n+1), qBinom (q^2) n j*q^j=qPochhammer (-q) q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrefl : ∑ j∈range (n+1), qBinom (q^2) n j*q^(n-j)=∑ j∈range (n+1),
        qBinom (q^2) n j*q^j := by
      rw [← sum_range_reflect]
      apply sum_congr rfl
      intro j hj
      have hjn : j≤n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hs := qBinom_add_symm (q^2) j (n-j)
      rw [Nat.add_sub_cancel' hjn] at hs
      rw [show n+1-1-j=n-j by omega,Nat.sub_sub_self hjn,← hs]
    rw [sum_range_succ',qPochhammer_succ,← ih]
    simp only [qBinom_succ_succ',add_mul,sum_add_distrib]
    have e1 : ∑ j∈range (n+1), qBinom (q^2) n (j+1)*q^(j+1)+qBinom (q^2) (n+1) 0*q^0=
        ∑ j∈range (n+1), qBinom (q^2) n j*q^j := by
      rw [qBinom_zero_right, ← qBinom_zero_right (q^2) n,
          ← sum_range_succ' (fun j => qBinom (q^2) n j*q^j),
        sum_range_succ,qBinom_eq_zero_of_lt _ (Nat.lt_succ_self n)]
      ring
    have e2 : ∑ j∈range (n+1), (q^2)^(n-j)*qBinom (q^2) n j*q^(j+1)=
        q^(n+1)*∑ j∈range (n+1), qBinom (q^2) n j*q^(n-j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hjn : j≤n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [← pow_mul]
      have : 2*(n-j)+(j+1)=(n+1)+(n-j) := by omega
      rw [show q^(2*(n-j))*qBinom (q^2) n j*q^(j+1)=qBinom (q^2) n j*(q^(2*(n-j))*q^(j+1)) by ring,
        ← pow_add,this,pow_add]
      ring
    rw [add_right_comm,e1,e2,hrefl]
    ring

/-- The alternating sum `∑_j (-1)^j [2n,j]_q = (q;q²)_n` (DLMF 17.2.E40). -/
@[dlmf 17.2.E40]
theorem q_binomial_alternating_even (q : ℂ) (n : ℕ) :
    ∑ j∈range (2*n+1), (-1:ℂ)^j*qBinom q (2*n) j=qPochhammer q (q^2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by ring, alternating_sum_qBinom_add_two, ih, qPochhammer_succ,
                                ← pow_mul, pow_succ]
    ring

end DLMF.QHypergeometric
