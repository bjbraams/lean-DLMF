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

/-!
# Quadratic transformations of the complete symmetric integrals (DLMF §19.22(i)–(ii))

Gauss and Landen transformations of the complete integrals (§19.22(i)), Bartky's
transformation and the AGM algorithms for `R_F`, `R_G`, `R_D` (§19.22(ii)).

## Main definitions

* `agmA`, `agmG`: the AGM sequences `aₙ`, `gₙ` of §19.8(i), indexed from `a₀`, `g₀`.
* `agmQ`: the sequence `Qₙ` of DLMF 19.22.11.

## Main results

* `symmetricEllipticRF_zero_sq`, `symmetricEllipticRG_zero_sq`, `symmetricEllipticRD_zero_sq`:
  quadratic transformations of the complete integrals (DLMF 19.22.1–19.22.3).
* `quadraticTransformationP_sub_real`: the last two identities of DLMF 19.22.6, for real data.
* `symmetricEllipticRJ_zero_sq_bartky`: Bartky's transformation (DLMF 19.22.7).
* `symmetricEllipticRF_zero_eq_inv_agm`, `symmetricEllipticRG_zero_agm`,
  `symmetricEllipticRD_zero_agm`: the AGM algorithms (DLMF 19.22.8–19.22.11).

## Implementation notes

(19.22.1) comes from `Carlson.TwoVariable.carlsonRK_sq_eq` and (19.22.8) from
`Carlson.TwoVariable.carlsonRK_sq_eq_inv_agm`, in `lean-codes`. The substitution
`s = u + √(u² + xy)` gives Bartky's transformation by pairing the values at `u` and `-u`.

## References

* NIST DLMF §19.22.

-/

public noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology NNReal

namespace DLMF.EllipticIntegrals

/-- If `ℜx, ℜy > 0`, the arithmetic mean has positive real part. -/
lemma re_half_add_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) : 0 < ((x + y) / 2).re := by
  simp; linarith

/-! ### §19.22(i) Complete integrals -/

/-- DLMF 19.22.1: `R_F(0, x², y²) = R_F(0, xy, a²)`, `a = (x + y)/2`, `Re x, Re y > 0`. -/
@[dlmf 19.22.E1]
theorem symmetricEllipticRF_zero_sq {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    symmetricEllipticRF 0 (x ^ 2) (y ^ 2) = symmetricEllipticRF 0 (x * y) (((x + y) / 2) ^ 2) := by
  have ha := re_half_add_pos hx hy
  rw [symmetricEllipticRF_zero_left (Complex.sq_mem_slitPlane_of_re_pos hx)
      (Complex.sq_mem_slitPlane_of_re_pos hy),
    symmetricEllipticRF_zero_left (Carlson.mul_mem_slitPlane_of_re_pos hx hy)
        (Complex.sq_mem_slitPlane_of_re_pos ha),
    symmetricEllipticR_of_mem _ _
        (vec2_mem_carlsonRSlitDomain (Complex.sq_mem_slitPlane_of_re_pos hx)
        (Complex.sq_mem_slitPlane_of_re_pos hy)),
    symmetricEllipticR_of_mem _ _
        (vec2_mem_carlsonRSlitDomain (Carlson.mul_mem_slitPlane_of_re_pos hx hy)
        (Complex.sq_mem_slitPlane_of_re_pos ha))]
  have h := Carlson.TwoVariable.carlsonRK_sq_eq x y hx hy
  rw [Carlson.TwoVariable.carlsonRK_comm (Complex.sq_mem_slitPlane_of_re_pos ha)
    (Carlson.mul_mem_slitPlane_of_re_pos hx hy)] at h
  unfold Carlson.TwoVariable.carlsonRK Carlson.TwoVariable.pair at h
  rw [show (-(1 / 2) : ℂ) = -1 / 2 by ring, h]

/-- `R_G(0, y, z) = (π/4) R_E(y, z)` on the slit plane. -/
theorem symmetricEllipticRG_zero_eq_carlsonRE {y z : ℂ} (hy : y ∈ slitPlane) (hz : z ∈ slitPlane) :
    symmetricEllipticRG 0 y z = (π / 4) * Carlson.carlsonRE y z := by
  rw [(symmetricEllipticRG_zero_left hy hz).1,
      symmetricEllipticR_of_mem _ _ (vec2_mem_carlsonRSlitDomain hy hz),
    Carlson.carlsonRE]
  congr 2; norm_num

/-- `R_F(0, y, z) = (π/2) R_K(y, z)` on the slit plane. -/
theorem symmetricEllipticRF_zero_eq_carlsonRK {y z : ℂ} (hy : y ∈ slitPlane) (hz : z ∈ slitPlane) :
    symmetricEllipticRF 0 y z = (π / 2) * Carlson.TwoVariable.carlsonRK y z := by
  rw [symmetricEllipticRF_zero_left hy hz,
      symmetricEllipticR_of_mem _ _ (vec2_mem_carlsonRSlitDomain hy hz),
    Carlson.TwoVariable.carlsonRK]
  congr 2; norm_num

/-- On `ℂ \ (-∞, 0]`, Carlson's `R_E(y, z)` (the `lean-codes` function) is symmetric. -/
theorem carlsonRE_comm_of_mem_slitPlane {y z : ℂ} (hy : y ∈ slitPlane) (hz : z ∈ slitPlane) :
    Carlson.carlsonRE y z = Carlson.carlsonRE z y := by
  unfold Carlson.carlsonRE Carlson.carlsonR
  rw [Carlson.TwoVariable.regCarlsonR_pair_swap _ _ _ hz hy]

/-- DLMF 19.22.2: `2R_G(0, x², y²) = 4R_G(0, xy, a²) - xy R_F(0, xy, a²)`, `Re x, Re y > 0`. -/
@[dlmf 19.22.E2]
theorem symmetricEllipticRG_zero_sq {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    2 * symmetricEllipticRG 0 (x ^ 2) (y ^ 2) =
      4 * symmetricEllipticRG 0 (x * y) (((x + y) / 2) ^ 2) - x * y *
          symmetricEllipticRF 0 (x * y) (((x + y) / 2) ^ 2) := by
  have ha := re_half_add_pos hx hy
  have hx2 := Complex.sq_mem_slitPlane_of_re_pos hx
  have hy2 := Complex.sq_mem_slitPlane_of_re_pos hy
  have hxy := Carlson.mul_mem_slitPlane_of_re_pos hx hy
  have ha2 := Complex.sq_mem_slitPlane_of_re_pos ha
  have hF := symmetricEllipticRF_zero_sq hx hy
  rw [symmetricEllipticRG_zero_eq_carlsonRE hx2 hy2, symmetricEllipticRG_zero_eq_carlsonRE hxy ha2,
    ← hF, symmetricEllipticRF_zero_eq_carlsonRK hx2 hy2, Carlson.carlsonRE_sq_eq hx hy,
    carlsonRE_comm_of_mem_slitPlane ha2 hxy]
  ring

/-- DLMF 19.22.3: `2y² R_D(0, x², y²) = (1/4)(y² - x²) R_D(0, xy, a²) + 3R_F(0, xy, a²)`. -/
@[dlmf 19.22.E3]
theorem symmetricEllipticRD_zero_sq {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    2 * y ^ 2 * symmetricEllipticRD 0 (x ^ 2) (y ^ 2) =
      (1 / 4) * (y ^ 2 - x ^ 2) * symmetricEllipticRD 0 (x * y) (((x + y) / 2) ^ 2) +
        3 * symmetricEllipticRF 0 (x * y) (((x + y) / 2) ^ 2) := by
  have ha := re_half_add_pos hx hy
  have hx2 := Complex.sq_mem_slitPlane_of_re_pos hx
  have hy2 := Complex.sq_mem_slitPlane_of_re_pos hy
  have hxy := Carlson.mul_mem_slitPlane_of_re_pos hx hy
  have ha2 := Complex.sq_mem_slitPlane_of_re_pos ha
  have F1 := symmetricEllipticRF_zero_sq hx hy
  by_cases hne : x ^ 2 - y ^ 2 = 0
  · have hxy' : x = y := by
      have : (x - y) * (x + y) = 0 := by linear_combination hne
      rcases mul_eq_zero.mp this with h | h
      · exact sub_eq_zero.mp h
      · have := congrArg re h; simp at this; linarith
    subst hxy'
    have hc := symmetricEllipticRF_zero_eq_symmetricEllipticRD hx2 hx2
    rw [show (x + x) / 2 = x by ring, ← sq] at *
    rw [show x ^ 2 - x ^ 2 = 0 by ring]
    linear_combination -hc
  · have A1 := (symmetricEllipticRG_zero_eq hx2 hy2).2
    have A2 := (symmetricEllipticRG_zero_eq hxy ha2).2
    have L := symmetricEllipticRG_zero_sq hx hy
    apply mul_left_cancel₀ hne
    linear_combination (-2 : ℂ) * A1 + 6 * L + 4 * A2 + (-6 * y ^ 2) * F1

/-- DLMF 19.22.6 (last two identities), real case `p ≥ x > 0`, `p ≥ y > 0`:
`p₊² - p₋² = √((p² - x²)(p² - y²))`, `4(p±² - a²) = (√(p² - x²) ± √(p² - y²))²`. -/
@[dlmf 19.22.E6]
theorem quadraticTransformationP_sub_real {x y p : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hpx : x ≤ p) (hpy : y ≤ p)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let P : ℝ := (Real.sqrt ((p + x) * (p + y)) + s * Real.sqrt ((p - x) * (p - y))) / 2
    let Q : ℝ := (Real.sqrt ((p + x) * (p + y)) - s * Real.sqrt ((p - x) * (p - y))) / 2
    P ^ 2 - Q ^ 2 = s * Real.sqrt ((p ^ 2 - x ^ 2) * (p ^ 2 - y ^ 2)) ∧
      4 * (P ^ 2 - ((x + y) / 2) ^ 2) =
        (Real.sqrt (p ^ 2 - x ^ 2) + s * Real.sqrt (p ^ 2 - y ^ 2)) ^ 2 := by
  intro P Q
  have hA : 0 ≤ (p + x) * (p + y) := mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ (p - x) * (p - y) := mul_nonneg (by linarith) (by linarith)
  have hC : 0 ≤ p ^ 2 - x ^ 2 := by nlinarith
  have hD : 0 ≤ p ^ 2 - y ^ 2 := by nlinarith
  have hAB : Real.sqrt ((p + x) * (p + y)) * Real.sqrt ((p - x) * (p - y)) =
      Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (p ^ 2 - y ^ 2) := by
    rw [← Real.sqrt_mul hA, ← Real.sqrt_mul hC]; congr 1; ring
  have hCD : Real.sqrt ((p ^ 2 - x ^ 2) * (p ^ 2 - y ^ 2)) =
      Real.sqrt (p ^ 2 - x ^ 2) * Real.sqrt (p ^ 2 - y ^ 2) := Real.sqrt_mul hC _
  have hA2 := Real.sq_sqrt hA
  have hB2 := Real.sq_sqrt hB
  have hC2 := Real.sq_sqrt hC
  have hD2 := Real.sq_sqrt hD
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [hCD]
  constructor
  · simp only [P, Q]; linear_combination s * hAB
  · simp only [P]
    linear_combination hA2 + s ^ 2 * hB2 - hC2 - s ^ 2 * hD2 + 2 * s * hAB +
      (-p * x - p * y + x * y + y ^ 2) * hs2
/-- The common kernel of the complete first and third kinds after substituting a square. -/
private def bartkyKernel (x y u : ℝ) : ℂ := (↑(√(u ^ 2 + x) * √(u ^ 2 + y) : ℝ) : ℂ)⁻¹

/-- Under the substitution `t = u²`, the Jacobian cancels the square root of the zero node. -/
private lemma smul_carlsonRootProduct_inv_sq {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (w : ℂ) : u • ((carlsonRootProduct 0 x y (u ^ 2))⁻¹ * w) = bartkyKernel x y u * w := by
  have h1 : ((↑(u ^ 2) : ℂ) + (x : ℂ)) = ((u ^ 2 + x : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((↑(u ^ 2) : ℂ) + (y : ℂ)) = ((u ^ 2 + y : ℝ) : ℂ) := by push_cast; ring
  simp only [real_smul, carlsonRootProduct, add_zero, h1, h2, bartkyKernel, ofReal_mul]
  rw [Carlson.ofReal_cpow_half (sq_nonneg u), Real.sqrt_sq hu.le,
    Carlson.ofReal_cpow_half (by positivity : 0 ≤ u ^ 2 + x),
    Carlson.ofReal_cpow_half (by positivity : 0 ≤ u ^ 2 + y)]
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.ne'
  simp only [mul_inv]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hu', one_mul]

/-- The complete symmetric kernel after the substitution `t = u²`, with any weight. -/
private lemma integral_bartkyKernel_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (W : ℝ → ℂ) :
    (∫ t in Ioi (0 : ℝ), (carlsonRootProduct 0 x y t)⁻¹ * W t) =
      2 * ∫ u in Ioi (0 : ℝ), bartkyKernel x y u * W (u ^ 2) := by
  rw [← integral_comp_rpow_Ioi_of_pos (p := 2) (by norm_num), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
  rw [mul_smul, smul_carlsonRootProduct_inv_sq hx hy hu, real_smul]
  norm_cast

/-- Integrability is preserved by the substitution `t = u²` in the complete symmetric kernel. -/
private lemma integrableOn_bartkyKernel_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {W : ℝ → ℂ}
    (hW : IntegrableOn (fun t : ℝ => (carlsonRootProduct 0 x y t)⁻¹ * W t) (Ioi 0)) :
    IntegrableOn (fun u : ℝ => bartkyKernel x y u * W (u ^ 2)) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_rpow_iff'
    (fun t : ℝ => (carlsonRootProduct 0 x y t)⁻¹ * W t) (p := 2) (by norm_num)).2 hW
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two] at h
  exact h.congr_fun (fun u hu => smul_carlsonRootProduct_inv_sq hx hy hu _) measurableSet_Ioi

/-- The first complete integral in the square-root variable. -/
private lemma symmetricEllipticRF_zero_eq_integral_bartkyKernel {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    symmetricEllipticRF 0 x y = ∫ u in Ioi (0 : ℝ), bartkyKernel x y u := by
  unfold symmetricEllipticRF
  have h := integral_bartkyKernel_mul hx hy (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  ring

/-- The third complete integral in the square-root variable. -/
private lemma symmetricEllipticRJ_zero_eq_integral_bartkyKernel {x y p : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) :
    symmetricEllipticRJ 0 x y p =
      3 * ∫ u in Ioi (0 : ℝ), bartkyKernel x y u * (↑(u ^ 2 + p) : ℂ)⁻¹ := by
  have hnp : ¬ IsNegReal (p : ℂ) := by
    simp only [IsNegReal, ofReal_re, ofReal_im, not_lt.mpr hp.le, and_false, not_false_eq_true]
  simp only [symmetricEllipticRJ, hnp, ↓reduceIte, mul_inv, ← ofReal_add]
  rw [integral_bartkyKernel_mul hx hy]
  ring

/-- The third complete symmetric kernel is integrable in the square-root variable. -/
private lemma integrableOn_bartkyKernel_mul_inv {x y p : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) :
    IntegrableOn (fun u : ℝ => bartkyKernel x y u * (↑(u ^ 2 + p) : ℂ)⁻¹) (Ioi 0) :=
  integrableOn_bartkyKernel_mul (W := fun t => (↑(t + p) : ℂ)⁻¹) hx hy
    (by
      simpa only [carlsonRootProduct, mul_inv, ofReal_add] using
        (integrableOn_symmetricEllipticRJ_integrand (a := 0) (Or.inr rfl)
          (ofReal_mem_slitPlane.2 hx) (ofReal_mem_slitPlane.2 hy) (ofReal_mem_slitPlane.2 hp)))

/-- The first complete symmetric kernel is integrable in the square-root variable. -/
private lemma integrableOn_bartkyKernel {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (bartkyKernel x y) (Ioi 0) := by
  simpa only [mul_one] using (integrableOn_bartkyKernel_mul (W := fun _ => 1) hx hy
    (by
      simpa only [carlsonRootProduct, mul_one] using
        (integrableOn_symmetricEllipticRF_integrand (a := 0) (Or.inr rfl)
          (ofReal_mem_slitPlane.2 hx) (ofReal_mem_slitPlane.2 hy))))

/-- The square-root kernel transformation under `s = u + √(u² + xy)` for Bartky's identity. -/
private lemma integral_bartkyKernel_transform {x y p : ℝ} (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) :
    let c := x * y
    let a := (x + y) / 2
    let v := (p ^ 2 + c) / (2 * p)
    let w := (p ^ 2 - c) / (2 * p)
    (2 * (p : ℂ) ^ 2) * (∫ u in Ioi (0 : ℝ), bartkyKernel (x ^ 2) (y ^ 2) u *
      (↑(u ^ 2 + p ^ 2) : ℂ)⁻¹) =
      (∫ u in Ioi (0 : ℝ), bartkyKernel c (a ^ 2) u) + (v * w : ℝ) *
        ∫ u in Ioi (0 : ℝ), bartkyKernel c (a ^ 2) u * (↑(u ^ 2 + v ^ 2) : ℂ)⁻¹ := by
  intro c a v w
  have hc : 0 < c := mul_pos hx hy
  have ha : 0 < a := by dsimp only [a]; positivity
  have hv : 0 < v := by dsimp only [v]; positivity
  let s (u : ℝ) := u + √(u ^ 2 + c)
  have hs (u : ℝ) : 0 < s u := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg u) (lt_add_of_pos_right _ hc)
    rw [Real.sqrt_sq_eq_abs] at h
    dsimp only [s]
    linarith [neg_abs_le u]
  have hq (u : ℝ) : 0 < √(u ^ 2 + c) := Real.sqrt_pos.2 (by positivity)
  have hprod (u : ℝ) : s u * s (-u) = c := by
    dsimp only [s]
    rw [neg_sq]
    linear_combination Real.sq_sqrt (by positivity : 0 ≤ u ^ 2 + c)
  have hsum (u : ℝ) : s u ^ 2 + s (-u) ^ 2 = 4 * u ^ 2 + 2 * c := by
    dsimp only [s]
    rw [neg_sq]
    linear_combination 2 * Real.sq_sqrt (by positivity : 0 ≤ u ^ 2 + c)
  have hstep (u : ℝ) : s u ^ 2 - 2 * s u * u = c := by
    dsimp only [s]
    linear_combination Real.sq_sqrt (by positivity : 0 ≤ u ^ 2 + c)
  have hderiv (u : ℝ) : HasDerivAt s (s u / √(u ^ 2 + c)) u := by
    have hd : HasDerivAt (fun w : ℝ => w ^ 2 + c) (2 * u) u := by
      simpa only [id_eq, Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide,
        pow_one, mul_one]
        using (((hasDerivAt_id u).pow 2).add_const c)
    refine ((hasDerivAt_id u).add (hd.sqrt (by positivity))).congr_deriv ?_
    dsimp only [s]
    field_simp [(hq u).ne']
    ring
  have hinj : InjOn s univ :=
    (strictMono_of_deriv_pos fun u => by
      rw [(hderiv u).deriv]
      exact div_pos (hs u) (hq u)).injective.injOn
  have hrange : s '' (univ : Set ℝ) = Ioi 0 := by
    ext b
    constructor
    · rintro ⟨u, -, rfl⟩
      exact hs u
    · intro hb
      have hb' : 0 < b := hb
      let u := (b - c / b) / 2
      refine ⟨u, mem_univ _, ?_⟩
      have hbq : 0 ≤ (b + c / b) / 2 := by positivity
      have hsq : ((b + c / b) / 2) ^ 2 = u ^ 2 + c := by
        dsimp only [u]
        field_simp [hb'.ne']
        ring
      have huv : √(u ^ 2 + c) = (b + c / b) / 2 := by
        rw [← hsq, Real.sqrt_sq hbq]
      dsimp only [s]
      rw [huv]
      dsimp only [u]
      ring
  let F (s : ℝ) := bartkyKernel (x ^ 2) (y ^ 2) s * (↑(s ^ 2 + p ^ 2) : ℂ)⁻¹
  let G (u : ℝ) := (1 / 2 : ℂ) * bartkyKernel c (a ^ 2) u * (↑(s u ^ 2 + p ^ 2) : ℂ)⁻¹
  have hF : IntegrableOn F (Ioi 0) :=
    integrableOn_bartkyKernel_mul_inv (sq_pos_of_pos hx) (sq_pos_of_pos hy) (sq_pos_of_pos hp)
  have hsg (u : ℝ) :
      √(s u ^ 2 + x ^ 2) * √(s u ^ 2 + y ^ 2) = 2 * s u * √(u ^ 2 + a ^ 2) := by
    have hsq : (s u ^ 2 + x ^ 2) * (s u ^ 2 + y ^ 2) = 4 * s u ^ 2 * (u ^ 2 + a ^ 2) := by
      have hstep' : s u ^ 2 - 2 * s u * u = x * y := hstep u
      dsimp only [a]
      linear_combination (s u ^ 2 - x * y + 2 * s u * u) * hstep'
    have hspos := hs u
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ s u ^ 2 + x ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ s u ^ 2 + y ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ u ^ 2 + a ^ 2)]
    rw [hsq]
    norm_num
  have hsubst (u : ℝ) : |s u / √(u ^ 2 + c)| • F (s u) = G u := by
    rw [abs_of_pos (div_pos (hs u) (hq u))]
    simp only [F, G, real_smul, bartkyKernel, hsg u, ofReal_div]
    simp only [ofReal_mul, ofReal_ofNat]
    have hs' : (s u : ℂ) ≠ 0 := ofReal_ne_zero.2 (hs u).ne'
    have hrt : (√(u ^ 2 + c) : ℂ) ≠ 0 := ofReal_ne_zero.2 (hq u).ne'
    have h_a : 0 < √(u ^ 2 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h_a' : (√(u ^ 2 + a ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 h_a.ne'
    field_simp [hs', hrt, h_a']
  have hsub : (∫ u in Ioi (0 : ℝ), F u) = ∫ u : ℝ, G u := by
    simpa only [hrange, setIntegral_univ, hsubst] using
      (integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun u _ => (hderiv u).hasDerivWithinAt) hinj F)
  have hG : Integrable G := by
    have H := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun u _ => (hderiv u).hasDerivWithinAt) hinj F)
    rw [hrange] at H
    simpa only [hsubst, integrableOn_univ] using H.1 hF
  have hGneg : Integrable (fun u : ℝ => G (-u)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp
      hG.aestronglyMeasurable).2 hG
  have hpair (u : ℝ) : (2 * (p : ℂ) ^ 2) * (G u + G (-u)) =
      bartkyKernel c (a ^ 2) u + (v * w : ℝ) *
        (bartkyKernel c (a ^ 2) u * (↑(u ^ 2 + v ^ 2) : ℂ)⁻¹) := by
    let D := s u ^ 2 + p ^ 2
    let E := s (-u) ^ 2 + p ^ 2
    have hD : 0 < D := by dsimp only [D]; positivity
    have hE : 0 < E := by dsimp only [E]; positivity
    have hV : 0 < u ^ 2 + v ^ 2 := by positivity
    have hpsum : D + E = 4 * u ^ 2 + 2 * c + 2 * p ^ 2 := by
      dsimp only [D, E]
      linear_combination hsum u
    have hpprod : D * E = 4 * p ^ 2 * (u ^ 2 + v ^ 2) := by
      have hvp : 2 * p * v = p ^ 2 + c := by
        dsimp only [v]
        field_simp [hp.ne']
      have hp2 := congrArg (fun t : ℝ => t ^ 2) (hprod u)
      have hv2 := congrArg (fun t : ℝ => t ^ 2) hvp
      dsimp only [D, E]
      linear_combination hp2 + p ^ 2 * hsum u - hv2
    have hsum_inv : p ^ 2 * (D⁻¹ + E⁻¹) = 1 + (v * w) * (u ^ 2 + v ^ 2)⁻¹ := by
      have H : D⁻¹ + E⁻¹ = (D + E) / (D * E) := by
        field_simp [hD.ne', hE.ne']
        ring
      rw [H, hpsum, hpprod]
      field_simp [hp.ne', hV.ne']
      dsimp only [v, w]
      field_simp [hp.ne']
      ring
    have hcomplex : (p : ℂ) ^ 2 * ((D : ℂ)⁻¹ + (E : ℂ)⁻¹) =
        1 + ((v * w : ℝ) : ℂ) * (↑(u ^ 2 + v ^ 2) : ℂ)⁻¹ := by
      exact_mod_cast hsum_inv
    have hsimpl : bartkyKernel c (a ^ 2) (-u) = bartkyKernel c (a ^ 2) u := by
      simp only [bartkyKernel, neg_sq]
    simp only [G, hsimpl]
    dsimp only [D, E] at hcomplex
    linear_combination bartkyKernel c (a ^ 2) u * hcomplex
  have hreflect := integral_comp_neg_Ioi (0 : ℝ) G
  simp only [neg_zero] at hreflect
  have hsplit : (∫ u : ℝ, G u) = ∫ u in Ioi (0 : ℝ), (G u + G (-u)) := by
    rw [← integral_add_compl measurableSet_Ioi hG, compl_Ioi, ← hreflect]
    rw [integral_add hG.integrableOn hGneg.integrableOn]
  rw [hsub, hsplit, ← integral_const_mul]
  simp only [hpair]
  rw [integral_add (integrableOn_bartkyKernel hc (sq_pos_of_pos ha))
    ((integrableOn_bartkyKernel_mul_inv hc (sq_pos_of_pos ha) (sq_pos_of_pos hv)).const_mul _),
    integral_const_mul]

/-- The weighted complete third integral is uniformly bounded by the first-kind integral. -/
lemma norm_sq_mul_symmetricEllipticRJ_zero_le {x y p : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) :
    ‖(2 * (p : ℂ) ^ 2) * symmetricEllipticRJ 0 x y (↑(p ^ 2) : ℂ)‖ ≤
      6 * (symmetricEllipticRF 0 x y).re := by
  let f (u : ℝ) := (6 * (p : ℂ) ^ 2) * (bartkyKernel x y u * (↑(u ^ 2 + p ^ 2) : ℂ)⁻¹)
  let g (u : ℝ) := (6 : ℂ) * bartkyKernel x y u
  have hG : IntegrableOn g (Ioi 0) := (integrableOn_bartkyKernel hx hy).const_mul _
  have hnorm (u : ℝ) : ‖f u‖ ≤ ‖g u‖ := by
    have hpos : 0 < u ^ 2 + p ^ 2 := by positivity
    have hratio : p ^ 2 * (u ^ 2 + p ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hpos]
      exact le_add_of_nonneg_left (sq_nonneg _)
    calc
      ‖f u‖ = (6 * ‖bartkyKernel x y u‖) * (p ^ 2 * (u ^ 2 + p ^ 2)⁻¹) := by
        simp only [f, norm_mul, norm_pow, norm_inv, Complex.norm_of_nonneg hp.le,
          Complex.norm_of_nonneg hpos.le]
        norm_num
        ring
      _ ≤ (6 * ‖bartkyKernel x y u‖) * 1 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = ‖g u‖ := by simp [g]
  have hGreal (u : ℝ) : ‖g u‖ = (g u).re := by
    simp only [g, bartkyKernel, ← ofReal_inv, ← ofReal_ofNat, ← ofReal_mul, ofReal_re,
      Complex.norm_of_nonneg (by positivity : 0 ≤ 6 * (√(u ^ 2 + x) * √(u ^ 2 + y))⁻¹)]
  rw [symmetricEllipticRJ_zero_eq_integral_bartkyKernel hx hy (sq_pos_of_pos hp),
    symmetricEllipticRF_zero_eq_integral_bartkyKernel hx hy, ← mul_assoc,
    show 2 * (p : ℂ) ^ 2 * 3 = 6 * (p : ℂ) ^ 2 by ring, ← integral_const_mul]
  calc
    ‖∫ u in Ioi (0 : ℝ), f u‖ ≤ ∫ u in Ioi (0 : ℝ), ‖g u‖ :=
      norm_integral_le_of_norm_le hG.norm (Eventually.of_forall hnorm)
    _ = (∫ u in Ioi (0 : ℝ), g u).re := by
      simp only [hGreal]
      exact integral_re hG
    _ = _ := by
      simp only [g, integral_const_mul, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]

/-- DLMF 19.22.7 (Bartky's transformation): `2p² R_J(0, x², y², p²) = v₊ v₋ R_J(0, xy, a², v₊²)
+ 3R_F(0, xy, a²)`, `v± = (p² ± xy)/(2p)`. Restricted to positive real `x, y, p`,
for which the positive square root of `v₊²` is `v₊`. -/
@[dlmf 19.22.E7 "restricted to positive real x, y and p"]
theorem symmetricEllipticRJ_zero_sq_bartky {x y p : ℂ} (hx : 0 < x.re) (hy : 0 < y.re)
    (hp : 0 < p.re) (hxReal : x.im = 0) (hyReal : y.im = 0) (hpReal : p.im = 0) :
    2 * p ^ 2 * symmetricEllipticRJ 0 (x ^ 2) (y ^ 2) (p ^ 2) =
      (p ^ 2 + x * y) / (2 * p) * ((p ^ 2 - x * y) / (2 * p)) *
          symmetricEllipticRJ 0 (x * y) (((x + y) / 2) ^ 2) (((p ^ 2 + x * y) / (2 * p)) ^ 2) +
        3 * symmetricEllipticRF 0 (x * y) (((x + y) / 2) ^ 2) := by
  have xR : ∃ R : ℝ, (R : ℂ) = x := by
    refine ⟨x.re, ?_⟩
    simpa only [hxReal, ofReal_zero, zero_mul, add_zero] using (re_add_im x)
  have yR : ∃ R : ℝ, (R : ℂ) = y := by
    refine ⟨y.re, ?_⟩
    simpa only [hyReal, ofReal_zero, zero_mul, add_zero] using (re_add_im y)
  have pR : ∃ R : ℝ, (R : ℂ) = p := by
    refine ⟨p.re, ?_⟩
    simpa only [hpReal, ofReal_zero, zero_mul, add_zero] using (re_add_im p)
  rcases xR with ⟨X, rfl⟩
  rcases yR with ⟨Y, rfl⟩
  rcases pR with ⟨P, rfl⟩
  simp only [ofReal_re] at hx hy hp
  let a := (X + Y) / 2
  let v := (P ^ 2 + X * Y) / (2 * P)
  let w := (P ^ 2 - X * Y) / (2 * P)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hv : 0 < v := by dsimp only [v]; positivity
  have hca : (a : ℂ) = ((X : ℂ) + Y) / 2 := by simp only [a, ofReal_div, ofReal_add, ofReal_ofNat]
  have hcv : (v : ℂ) = ((P : ℂ) ^ 2 + X * Y) / (2 * P) := by
    simp only [v, ofReal_div, ofReal_add, ofReal_ofNat, ofReal_mul, ofReal_pow]
  have hcw : (w : ℂ) = ((P : ℂ) ^ 2 - X * Y) / (2 * P) := by
    simp only [w, ofReal_div, ofReal_sub, ofReal_ofNat, ofReal_mul, ofReal_pow]
  rw [← hca, ← hcv, ← hcw]
  simp only [← ofReal_pow, ← ofReal_mul]
  rw [symmetricEllipticRJ_zero_eq_integral_bartkyKernel (sq_pos_of_pos hx) (sq_pos_of_pos hy)
      (sq_pos_of_pos hp),
    symmetricEllipticRJ_zero_eq_integral_bartkyKernel (mul_pos hx hy) (sq_pos_of_pos ha)
      (sq_pos_of_pos hv),
    symmetricEllipticRF_zero_eq_integral_bartkyKernel (mul_pos hx hy) (sq_pos_of_pos ha)]
  have h := integral_bartkyKernel_transform hx hy hp
  dsimp only at h
  rw [ofReal_mul] at h
  rw [ofReal_pow, ofReal_mul]
  linear_combination 3 * h

/-! ### §19.22(ii) The AGM -/

/-- DLMF 19.22.8: `(2/π) R_F(0, a₀², g₀²) = 1/M(a₀, g₀)` for `a₀, g₀ > 0` (DLMF assumes
`a₀ ≥ g₀`; not needed). -/
@[dlmf 19.22.E8]
theorem symmetricEllipticRF_zero_eq_inv_agm {a₀ g₀ : ℝ≥0} (ha : 0 < a₀) (hg : 0 < g₀) :
    (2 / π) * symmetricEllipticRF 0 (((a₀ : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) =
      ((NNReal.agm a₀ g₀ : ℝ) : ℂ)⁻¹ := by
  have hx : (0 : ℝ) < (((a₀ : ℝ) : ℂ)).re := by simpa using ha
  have hy : (0 : ℝ) < (((g₀ : ℝ) : ℂ)).re := by simpa using hg
  rw [symmetricEllipticRF_zero_left (Complex.sq_mem_slitPlane_of_re_pos hx)
      (Complex.sq_mem_slitPlane_of_re_pos hy),
    symmetricEllipticR_of_mem _ _
        (vec2_mem_carlsonRSlitDomain (Complex.sq_mem_slitPlane_of_re_pos hx)
        (Complex.sq_mem_slitPlane_of_re_pos hy)),
    ← Carlson.TwoVariable.carlsonRK_sq_eq_inv_agm ha hg]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold Carlson.TwoVariable.carlsonRK Carlson.TwoVariable.pair
  rw [show (-(1 / 2) : ℂ) = -1 / 2 by ring]
  field_simp

/-- The AGM sequences `(aₙ, gₙ)` of DLMF §19.8(i), with `a₀, g₀` at index zero and
`cₙ² = aₙ² - gₙ²`. Mathlib's `NNReal.agmSequences` stores `(gₙ₊₁, aₙ₊₁)` at index `n`. -/
@[expose]
def agmA (a₀ g₀ : ℝ≥0) : ℕ → ℝ
  | 0 => a₀
  | n + 1 => ((NNReal.agmSequences a₀ g₀ n).2 : ℝ)

/-- The geometric-mean sequence `gₙ` (`g₀` at index 0). -/
@[expose]
def agmG (a₀ g₀ : ℝ≥0) : ℕ → ℝ
  | 0 => g₀
  | n + 1 => ((NNReal.agmSequences a₀ g₀ n).1 : ℝ)

/-- The AGM recurrence for the arithmetic means: `a_{n+1} = (aₙ + gₙ)/2` (DLMF 19.8.1). -/
lemma agmA_succ (a₀ g₀ : ℝ≥0) (n : ℕ) :
    agmA a₀ g₀ (n + 1) = (agmA a₀ g₀ n + agmG a₀ g₀ n) / 2 := by
  cases n with
  | zero => simp only [agmA, agmG, NNReal.agmSequences_zero]; push_cast; ring
  | succ k =>
    simp only [agmA, agmG]
    rw [NNReal.agmSequences_succ' (n := k)]
    push_cast; ring

/-- The AGM recurrence for the geometric means: `g_{n+1} = √(aₙ gₙ)` (DLMF 19.8.1). -/
lemma agmG_succ (a₀ g₀ : ℝ≥0) (n : ℕ) :
    agmG a₀ g₀ (n + 1) = Real.sqrt (agmA a₀ g₀ n * agmG a₀ g₀ n) := by
  cases n with
  | zero => simp only [agmA, agmG, NNReal.agmSequences_zero, Real.coe_sqrt, NNReal.coe_mul]
  | succ k =>
    simp only [agmA, agmG]
    rw [NNReal.agmSequences_succ' (n := k)]
    simp only [Real.coe_sqrt, NNReal.coe_mul, mul_comm]

/-- The DLMF AGM sequences agree with lean-codes' `Carlson.agmSeq`. -/
private lemma agmSeq_eq_agmA_agmG (a₀ g₀ : ℝ≥0) (n : ℕ) :
    Carlson.agmSeq a₀ g₀ n = (agmA a₀ g₀ n, agmG a₀ g₀ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Carlson.agmSeq_succ, ih, agmA_succ, agmG_succ]
    rfl

/-- DLMF 19.22.9: `(4/π) R_G(0, a₀², g₀²) = (1/M)(a₀² - ∑_{n≥0} 2^{n-1} cₙ²)
= (1/M)(a₁² - ∑_{n≥2} 2^{n-1} cₙ²)`, `cₙ² = aₙ² - gₙ²`, `a₀ ≥ g₀ > 0`. -/
@[dlmf 19.22.E9]
theorem symmetricEllipticRG_zero_agm {a₀ g₀ : ℝ≥0} (hg : 0 < g₀) (hag : g₀ ≤ a₀) :
    (4 / π) * symmetricEllipticRG 0 (((a₀ : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) =
        ((((NNReal.agm a₀ g₀ : ℝ))⁻¹ * ((a₀ : ℝ) ^ 2 -
          ∑' n : ℕ, (2 : ℝ) ^ ((n : ℤ) - 1) * (agmA a₀ g₀ n ^ 2 - agmG a₀ g₀ n ^ 2)) : ℝ) : ℂ) ∧
      (4 / π) * symmetricEllipticRG 0 (((a₀ : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) =
        ((((NNReal.agm a₀ g₀ : ℝ))⁻¹ * (agmA a₀ g₀ 1 ^ 2 -
          ∑' n : ℕ, (2 : ℝ) ^ ((n : ℤ) + 1) *
              (agmA a₀ g₀ (n + 2) ^ 2 - agmG a₀ g₀ (n + 2) ^ 2)) : ℝ) : ℂ) := by
  have ha : (0 : ℝ) < a₀ := lt_of_lt_of_le (by exact_mod_cast hg) (by exact_mod_cast hag)
  have hg' : (0 : ℝ) < g₀ := by exact_mod_cast hg
  set M : ℝ := (NNReal.agm a₀ g₀ : ℝ) with hM_def
  have hMpos : 0 < M := by
    have := NNReal.agm_pos (x := a₀) (y := g₀) (by exact_mod_cast ha) hg
    exact_mod_cast this
  have hM0 : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hMpos.ne'
  have hK : Carlson.TwoVariable.carlsonRK (((a₀ : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) = (M : ℂ)⁻¹ :=
    Carlson.TwoVariable.carlsonRK_sq_eq_inv_agm (x := a₀) (y := g₀) (by exact_mod_cast ha) hg
  have hX : ∀ n, Carlson.agmX a₀ g₀ n = (agmA a₀ g₀ n : ℂ) := fun n => by
    simp [Carlson.agmX, agmSeq_eq_agmA_agmG]
  have hY : ∀ n, Carlson.agmY a₀ g₀ n = (agmG a₀ g₀ n : ℂ) := fun n => by
    simp [Carlson.agmY, agmSeq_eq_agmA_agmG]
  set RE := Carlson.carlsonRE (((a₀ : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) with hRE
  have hRG : (4 / π) * symmetricEllipticRG 0 (((a₀ : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) = RE := by
    rw [symmetricEllipticRG_zero_eq_carlsonRE (Complex.sq_mem_slitPlane_of_re_pos
        (by simpa using ha))
      (Complex.sq_mem_slitPlane_of_re_pos (by simpa using hg'))]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hRE]
    field_simp
  have hH := Carlson.hasSum_agmA_zero (x := a₀) (y := g₀) ha hg'
  have hA0 : Carlson.agmA a₀ g₀ 0 = 2 * (RE - ((a₀ : ℝ) : ℂ) ^ 2 * (M : ℂ)⁻¹) := by
    rw [← hK]
    simp [Carlson.agmA, Carlson.agmX, Carlson.agmY, Carlson.agmSeq_zero, RE]
  rw [hK, hA0] at hH
  have hS : HasSum (fun n : ℕ => (((2 : ℝ) ^ ((n : ℤ) - 1) *
      (agmA a₀ g₀ n ^ 2 - agmG a₀ g₀ n ^ 2) : ℝ) : ℂ)) (((a₀ : ℝ) : ℂ) ^ 2 - RE * M) := by
    convert hH.mul_left (-(M : ℂ) / 2) using 1
    · funext n
      rw [hX, hY, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one]
      push_cast
      field_simp
      ring
    · field_simp
      ring
  have hsumR : Summable (fun n : ℕ => (2 : ℝ) ^ ((n : ℤ) - 1) *
      (agmA a₀ g₀ n ^ 2 - agmG a₀ g₀ n ^ 2)) := Complex.summable_ofReal.mp hS.summable
  have hT : ((∑' n : ℕ, (2 : ℝ) ^ ((n : ℤ) - 1) * (agmA a₀ g₀ n ^ 2 - agmG a₀ g₀ n ^ 2) : ℝ) : ℂ)
      = ((a₀ : ℝ) : ℂ) ^ 2 - RE * M := by
    rw [Complex.ofReal_tsum]; exact hS.tsum_eq
  have h1 : (4 / π) * symmetricEllipticRG 0 (((a₀ : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) =
      ((((NNReal.agm a₀ g₀ : ℝ))⁻¹ * ((a₀ : ℝ) ^ 2 -
        ∑' n : ℕ, (2 : ℝ) ^ ((n : ℤ) - 1) * (agmA a₀ g₀ n ^ 2 - agmG a₀ g₀ n ^ 2)) : ℝ) : ℂ) := by
    rw [hRG, ← hM_def, ofReal_mul, ofReal_sub, hT, ofReal_inv]
    push_cast
    field_simp
    ring
  refine ⟨h1, h1.trans ?_⟩
  congr 1
  congr 1
  rw [← hsumR.sum_add_tsum_nat_add 2]
  have hA1 := agmA_succ a₀ g₀ 0
  have hG1 := agmG_succ a₀ g₀ 0
  have hG1sq : agmG a₀ g₀ 1 ^ 2 = agmA a₀ g₀ 0 * agmG a₀ g₀ 0 := by
    rw [hG1, Real.sq_sqrt (by simp only [agmA, agmG]; positivity)]
  have htail : ∀ n : ℕ, (2 : ℝ) ^ (((n + 2 : ℕ) : ℤ) - 1) *
      (agmA a₀ g₀ (n + 2) ^ 2 - agmG a₀ g₀ (n + 2) ^ 2) =
      (2 : ℝ) ^ ((n : ℤ) + 1) * (agmA a₀ g₀ (n + 2) ^ 2 - agmG a₀ g₀ (n + 2) ^ 2) := by
    intro n; congr 2; push_cast; ring
  simp_rw [htail]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one]
  rw [hA1, hG1sq]
  simp only [agmA, agmG]
  norm_num
  ring

/-- DLMF 19.22.11: `Q₀ = 1`, `Qₙ₊₁ = (1/2) Qₙ (aₙ - gₙ)/(aₙ + gₙ)`. -/
@[expose]
def agmQ (a₀ g₀ : ℝ≥0) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 / 2) * agmQ a₀ g₀ n * (agmA a₀ g₀ n - agmG a₀ g₀ n) / (agmA a₀ g₀ n + agmG a₀ g₀ n)

/-- Helper for 19.22.9/19.22.10 (any `a₀, g₀ > 0`):
`∑ₙ 2^{n-1} cₙ² = a₀² - (4/π) M R_G(0, a₀², g₀²)`. -/
private lemma hasSum_agm_symmetricEllipticRG {a₀ g₀ : ℝ≥0} (ha₀ : 0 < a₀) (hg : 0 < g₀) :
    HasSum (fun n : ℕ => (((2 : ℝ) ^ ((n : ℤ) - 1) *
      (agmA a₀ g₀ n ^ 2 - agmG a₀ g₀ n ^ 2) : ℝ) : ℂ))
      (((a₀ : ℝ) : ℂ) ^ 2 - (4 / π) *
          symmetricEllipticRG 0 (((a₀ : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) *
        (NNReal.agm a₀ g₀ : ℝ)) := by
  have ha : (0 : ℝ) < a₀ := by exact_mod_cast ha₀
  have hg' : (0 : ℝ) < g₀ := by exact_mod_cast hg
  set M : ℝ := (NNReal.agm a₀ g₀ : ℝ) with hM_def
  have hMpos : 0 < M := by
    have := NNReal.agm_pos (x := a₀) (y := g₀) ha₀ hg
    exact_mod_cast this
  have hK : Carlson.TwoVariable.carlsonRK (((a₀ : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) = (M : ℂ)⁻¹ :=
    Carlson.TwoVariable.carlsonRK_sq_eq_inv_agm (x := a₀) (y := g₀) ha₀ hg
  have hX : ∀ n, Carlson.agmX a₀ g₀ n = (agmA a₀ g₀ n : ℂ) := fun n => by
    simp [Carlson.agmX, agmSeq_eq_agmA_agmG]
  have hY : ∀ n, Carlson.agmY a₀ g₀ n = (agmG a₀ g₀ n : ℂ) := fun n => by
    simp [Carlson.agmY, agmSeq_eq_agmA_agmG]
  set RE := Carlson.carlsonRE (((a₀ : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) with hRE
  have hRG : (4 / π) * symmetricEllipticRG 0 (((a₀ : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) = RE := by
    rw [symmetricEllipticRG_zero_eq_carlsonRE (Complex.sq_mem_slitPlane_of_re_pos
        (by simpa using ha))
      (Complex.sq_mem_slitPlane_of_re_pos (by simpa using hg'))]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hRE]
    field_simp
  have hH := Carlson.hasSum_agmA_zero (x := a₀) (y := g₀) ha hg'
  have hA0 : Carlson.agmA a₀ g₀ 0 = 2 * (RE - ((a₀ : ℝ) : ℂ) ^ 2 * (M : ℂ)⁻¹) := by
    rw [← hK]
    simp [Carlson.agmA, Carlson.agmX, Carlson.agmY, Carlson.agmSeq_zero, RE]
  rw [hK, hA0] at hH
  rw [hRG]
  have hM0 : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hMpos.ne'
  convert hH.mul_left (-(M : ℂ) / 2) using 1
  · funext n
    rw [hX, hY, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one]
    push_cast
    field_simp
    ring
  · field_simp
    ring

/-- Helper for 19.22.10: `Qₙ (a₀² - g₀²) = 2ⁿ cₙ²`. -/
private lemma agmQ_mul {a₀ g₀ : ℝ≥0} (ha₀ : 0 < a₀) (hg : 0 < g₀) (n : ℕ) :
    agmQ a₀ g₀ n * ((a₀ : ℝ) ^ 2 - (g₀ : ℝ) ^ 2) =
      2 ^ n * (agmA a₀ g₀ n ^ 2 - agmG a₀ g₀ n ^ 2) := by
  have ha' : (0 : ℝ) < a₀ := ha₀
  have hg' : (0 : ℝ) < g₀ := hg
  have hnn : ∀ m, 0 ≤ agmA a₀ g₀ m ∧ 0 ≤ agmG a₀ g₀ m := fun m => by
    cases m <;> simp only [agmA, agmG] <;> exact ⟨NNReal.coe_nonneg _, NNReal.coe_nonneg _⟩
  have hpos : ∀ m, 0 < agmA a₀ g₀ m + agmG a₀ g₀ m := by
    intro m
    cases m with
    | zero => simp only [agmA, agmG]; linarith
    | succ m =>
      have h := agmA_succ a₀ g₀ m
      have hm := hnn m
      have hm' := hnn (m + 1)
      by_contra hc
      have h0 : agmA a₀ g₀ (m + 1) = 0 := by linarith
      rw [h0] at h
      -- then aₘ = gₘ = 0, impossible by induction from a₀ > 0
      have : ∀ k, 0 < agmA a₀ g₀ k + agmG a₀ g₀ k → 0 < agmA a₀ g₀ (k + 1) := fun k hk => by
        rw [agmA_succ]; linarith
      have hk : ∀ k, 0 < agmA a₀ g₀ k := by
        intro k
        induction k with
        | zero => simpa [agmA] using ha'
        | succ k ih => exact this k (by linarith [(hnn k).2])
      linarith [hk (m + 1)]
  induction n with
  | zero => simp [agmQ, agmA, agmG]
  | succ n ih =>
    have hA := agmA_succ a₀ g₀ n
    have hG : agmG a₀ g₀ (n + 1) ^ 2 = agmA a₀ g₀ n * agmG a₀ g₀ n := by
      rw [agmG_succ, Real.sq_sqrt (mul_nonneg (hnn n).1 (hnn n).2)]
    have hp := (hpos n).ne'
    rw [agmQ, hG, hA]
    field_simp
    linear_combination 2 * (agmA a₀ g₀ n - agmG a₀ g₀ n) * ih

/-- DLMF 19.22.10 with 19.22.11: `R_D(0, g₀², a₀²) = 3π/(4 M a₀²) ∑ Qₙ`, `a₀, g₀ > 0`
(here DLMF does not need `a₀ ≥ g₀`). -/
@[dlmf 19.22.E10, dlmf 19.22.E11]
theorem symmetricEllipticRD_zero_agm {a₀ g₀ : ℝ≥0} (ha : 0 < a₀) (hg : 0 < g₀) :
    HasSum (fun n => ((3 * π / (4 * (NNReal.agm a₀ g₀ : ℝ) * (a₀ : ℝ) ^ 2) * agmQ a₀ g₀ n : ℝ) : ℂ))
      (symmetricEllipticRD 0 (((g₀ : ℝ) : ℂ) ^ 2) (((a₀ : ℝ) : ℂ) ^ 2)) := by
  have ha' : (0 : ℝ) < a₀ := ha
  have hg' : (0 : ℝ) < g₀ := hg
  set M : ℝ := (NNReal.agm a₀ g₀ : ℝ) with hM_def
  have hMpos : 0 < M := by
    have := NNReal.agm_pos (x := a₀) (y := g₀) ha hg
    exact_mod_cast this
  have hy : (((g₀ : ℝ) : ℂ) ^ 2) ∈ slitPlane := Complex.sq_mem_slitPlane_of_re_pos
      (by simpa using hg')
  have hz : (((a₀ : ℝ) : ℂ) ^ 2) ∈ slitPlane := Complex.sq_mem_slitPlane_of_re_pos
      (by simpa using ha')
  by_cases hag : a₀ = g₀
  · subst hag
    have hM : M = a₀ := by rw [hM_def, NNReal.agm_self]
    have hQ : ∀ n, agmQ a₀ a₀ (n + 1) = 0 := by
      intro n
      induction n with
      | zero => simp [agmQ, agmA, agmG]
      | succ n ih => rw [agmQ, ih]; ring
    rw [symmetricEllipticRD_zero_self hz]
    have hpow : (((a₀ : ℝ) : ℂ) ^ 2) ^ (-3 / 2 : ℂ) = (((a₀ : ℝ) ^ 3 : ℝ) : ℂ)⁻¹ := by
      rw [show (((a₀ : ℝ) : ℂ) ^ 2) = (((a₀ : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
        show (-3 / 2 : ℂ) = ((-3 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul ha'.le]
      rw [← ofReal_inv, ← Real.rpow_natCast, ← Real.rpow_neg ha'.le]
      norm_num
    rw [hpow]
    convert hasSum_ite_eq 0 ((3 * π / (4 * M * (a₀ : ℝ) ^ 2) : ℝ) : ℂ) using 1
    · funext n
      cases n with
      | zero => simp [agmQ]
      | succ n => simp [hQ n]
    · rw [hM]; push_cast; field_simp
  · have hc0 : (a₀ : ℝ) ^ 2 - (g₀ : ℝ) ^ 2 ≠ 0 := by
      intro h
      apply hag
      have : (a₀ : ℝ) = g₀ := by nlinarith [sq_nonneg ((a₀ : ℝ) - g₀), sq_nonneg ((a₀ : ℝ) + g₀)]
      exact_mod_cast this
    have H := (hasSum_agm_symmetricEllipticRG ha hg).mul_left
      (((3 * π / (4 * M * (a₀ : ℝ) ^ 2) * (2 / ((a₀ : ℝ) ^ 2 - (g₀ : ℝ) ^ 2)) : ℝ) : ℂ))
    convert H using 1
    · funext n
      have hq := agmQ_mul ha hg n
      have hq' : agmQ a₀ g₀ n = 2 * ((2 : ℝ) ^ ((n : ℤ) - 1) *
          (agmA a₀ g₀ n ^ 2 - agmG a₀ g₀ n ^ 2)) / ((a₀ : ℝ) ^ 2 - (g₀ : ℝ) ^ 2) := by
        rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one, eq_div_iff hc0, hq]
        ring
      rw [← ofReal_mul, hq']
      congr 1
      ring
    · have h2 := two_mul_symmetricEllipticRG (x := 0) (Or.inr rfl) hy hz
      rw [zero_cpow (by norm_num), zero_mul, zero_mul, add_zero] at h2
      have hF := symmetricEllipticRF_zero_eq_inv_agm ha hg
      have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      have hM0 : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hMpos.ne'
      have hc0' : (((a₀ : ℝ) : ℂ) ^ 2 - ((g₀ : ℝ) : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hc0
      have ha0 : ((a₀ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha'.ne'
      have hFv : symmetricEllipticRF 0 (((a₀ : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2) = π / (2 * M) := by
        have h' := hF
        rw [div_mul_eq_mul_div, div_eq_iff hπ] at h'
        have hMinv : (M : ℂ) * (M : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hM0
        rw [eq_div_iff (mul_ne_zero two_ne_zero hM0)]
        linear_combination (M : ℂ) * h' + π * hMinv
      rw [symmetricEllipticRF_comm_right, hFv, symmetricEllipticRG_comm_right] at h2
      have hRD : symmetricEllipticRD 0 (((g₀ : ℝ) : ℂ) ^ 2) (((a₀ : ℝ) : ℂ) ^ 2) =
          3 * (((a₀ : ℝ) : ℂ) ^ 2 * (π / (2 * M)) -
            2 * symmetricEllipticRG 0 (((a₀ : ℝ) : ℂ) ^ 2) (((g₀ : ℝ) : ℂ) ^ 2)) /
          (((a₀ : ℝ) : ℂ) ^ 2 * (((a₀ : ℝ) : ℂ) ^ 2 - ((g₀ : ℝ) : ℂ) ^ 2)) := by
        rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 ha0) hc0')]
        linear_combination 3 * h2
      rw [hRD]
      push_cast
      field_simp
      ring

end DLMF.EllipticIntegrals
