/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Airy.Zeros.RealAndAi
public import DLMF.ParabolicCylinder.Uniform.ExpansionData
import DLMF.ParabolicCylinder.RealZeros

/-!
# Turning-point expansions and large-parameter zeros of parabolic cylinder functions

This file treats the parameter scaling of Weber's equation (DLMF 12.10.1–12.10.2), uniform
Airy-type expansions near the turning points (DLMF 12.10.35–12.10.38), and the asymptotic
expansions of the real zeros for large parameter (DLMF 12.11.4–12.11.9).

## Main definitions

* `parabolicCylinderAiryEnvelope`: absolute Airy envelopes, which give uniform error bounds through
  zeros.
* `HasCylinderAiryExpansion`: a uniform Airy-type cylinder expansion on a real set.
* `parabolicCylinderDescendingZero`: the real zeros counted in descending order.
* `parabolicCylinderZeroP1`: the first correction in the turning-point zero expansion (DLMF
  12.11.6).
* `parabolicCylinderFirstZeroCoeff`: the exact coefficients of DLMF 12.11.9.

## Main results

* `parabolicCylinder_parameter_scaling`: the scaled form of Weber's equation (DLMF 12.10.1–12.10.2).
* `parabolicCylinder_airy_uniform`: uniform Airy-type expansions (DLMF 12.10.35–12.10.38).
* `parabolicCylinderZeroP1_limit`: the removable limit defining `parabolicCylinderZeroP1` (DLMF
  12.11.6).
* `parabolicCylinderU_real_zeros_expansion`, `parabolicCylinderUDeriv_real_zeros_expansion`: the
  zero expansions
  DLMF 12.11.4–12.11.5 and 12.11.7–12.11.8.
* `parabolicCylinderFirstZero_expansion`, `parabolicCylinderFirstZero_coefficients`: the expansion
  of the largest zero
  and the structure of its coefficients (DLMF 12.11.9).

## Implementation notes

The removable limit 12.11.6 at `ζ = 0` is obtained by rationalizing `p₁` with the relation
`(t² - 1) = d² ζ` of the turning-point coordinate and inserting the Taylor polynomial of the
inverse coordinate (DLMF 12.10.41); the rationalized numerator vanishes to fifth order.
The coefficients of DLMF 12.11.9 are given exactly rather than by the rounded decimals of the
source; their decimal values are out of scope.
-/

public noncomputable section
open Complex Filter Set MeasureTheory Asymptotics DLMF.Hypergeometric DLMF
open scoped Real Topology Nat
open DLMF.Core

namespace DLMF.Confluent

open DLMF.Airy

/-- Second derivative of a linear rescaling: `(f(c t))'' = c² f''(c t)`. -/
theorem iteratedDeriv_two_comp_const_mul {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf2 : Differentiable ℂ (deriv f)) (c t : ℂ) :
    iteratedDeriv 2 (fun t => f (c*t)) t = c^2 * iteratedDeriv 2 f (c*t) := by
  have hl : ∀ w : ℂ, HasDerivAt (fun w : ℂ => c*w) c w := fun w =>
    ((hasDerivAt_id w).const_mul c).congr_deriv (mul_one c)
  have d1 : deriv (fun t => f (c*t)) = fun t => deriv f (c*t) * c := by
    funext w; exact ((hf _).hasDerivAt.comp w (hl w)).deriv
  have d2 : deriv (fun t => deriv f (c*t) * c) t = deriv (deriv f) (c*t) * c * c :=
    (((hf2 _).hasDerivAt.comp t (hl t)).mul_const c).deriv
  rw [show (2:ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ,
    iteratedDeriv_one, d1, d2]
  ring

/-- DLMF 12.10.1–12.10.2: if `f` solves `f'' = (z²/4 + sμ²/2) f`, then `w(t) = f(μt√2)` solves `w''
= μ⁴ (t² + s) w`. -/
@[dlmf 12.10.E1, dlmf 12.10.E2]
theorem parabolicCylinder_parameter_scaling (μ : ℝ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hf2 : Differentiable ℂ (deriv f)) (s : ℂ)
    (hode : ∀ z, iteratedDeriv 2 f z-(z^2/4+s*μ^2/2)*f z=0) (t : ℂ) :
    iteratedDeriv 2 (fun t : ℂ => f (μ*t*Real.sqrt 2)) t=(μ:ℂ)^4*(t^2+s)*f (μ*t*Real.sqrt 2) := by
  have hs2 : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have e : (fun t : ℂ => f (μ*t*Real.sqrt 2)) = fun t => f ((μ*Real.sqrt 2)*t) := by
    funext t; ring_nf
  rw [e, iteratedDeriv_two_comp_const_mul hf hf2, show (μ:ℂ)*t*Real.sqrt 2 =
      (μ*Real.sqrt 2)*t by ring]
  have h := hode ((μ*Real.sqrt 2)*t)
  linear_combination (μ*Real.sqrt 2:ℂ)^2 * h + (μ:ℂ)^4 * f ((μ*Real.sqrt 2)*t) *
    (((Real.sqrt 2:ℂ)^2+2)*t^2/4 + s/2) * hs2

/-- Absolute Airy envelopes allow uniform error bounds through zeros. -/
@[expose]
def parabolicCylinderAiryEnvelope (A D : ℂ → ℂ) (isDeriv : Bool) (μ t : ℝ) : ℝ :=
  let u : ℂ := ((μ^(4/3:ℝ):ℝ):ℂ)*parabolicCylinderZeta t; if isDeriv then μ^(-4/3:ℝ)*‖A u‖+‖D u‖
      else
      ‖A u‖+μ^(-8/3:ℝ)*‖D u‖

/-- A uniform Airy-type cylinder expansion on the indicated real set, with both coefficient series
and the derivative scaling controlled at every truncation order. -/
@[expose]
def HasCylinderAiryExpansion (F : ℝ → ℝ → ℂ) (A D : ℂ → ℂ) (isDeriv : Bool) (S : Set ℝ) : Prop :=
  ∀ N : ℕ, (fun p : ℝ × ℝ => let μ:=p.1; let t:=p.2; let ζ:=parabolicCylinderZeta t;
      let u : ℂ:=((μ^(4/3:ℝ):ℝ):ℂ)*ζ;
      F μ t-(if isDeriv then
      A u/(μ:ℂ)^(4/3:ℂ)*(∑ s ∈ Finset.range N, parabolicCylinderAiryC s ζ/(μ:ℂ)^(4*s))+D
      u*(∑ s ∈ Finset.range N, parabolicCylinderAiryD s ζ/(μ:ℂ)^(4*s)) else
      A u*(∑ s ∈ Finset.range N, parabolicCylinderAiryA s ζ/(μ:ℂ)^(4*s))+D
      u/(μ:ℂ)^(8/3:ℂ)*(∑ s ∈ Finset.range N, parabolicCylinderAiryB s ζ/(μ:ℂ)^(4*s))))
          =O[parabolicCylinderUniformFilter S]
      (fun p : ℝ × ℝ => p.1^(-(4*N:ℝ))*parabolicCylinderAiryEnvelope A D isDeriv p.1 p.2)

/-- A cylinder normalizer gives uniform Airy-type expansions of U and its derivative through the
turning point, for `t ≥ -1+δ`. -/
@[dlmf 12.10.E35, dlmf 12.10.E36, dlmf 12.10.E37, dlmf 12.10.E38]
theorem parabolicCylinder_airy_uniform  :
    ∃ g : ℝ → ℂ, IsCylinderGNormalizer g ∧ ∀ δ : ℝ, 0 < δ → δ < 2 →
        HasCylinderAiryExpansion
        (fun μ t => parabolicCylinderU (-μ^2/2)
        (μ*t*Real.sqrt 2)/(2*Real.sqrt π*(μ:ℂ)^(1/3:ℂ)*g μ*parabolicCylinderPhi
            (parabolicCylinderZeta t))) airyAi airyAiDeriv
        false (Ici (-1+δ)) ∧
        HasCylinderAiryExpansion
        (fun μ t => parabolicCylinderUDeriv (-μ^2/2)
        (μ*t*Real.sqrt 2)/(Real.sqrt (2*π)*(μ:ℂ)^(2/3:ℂ)*g μ/parabolicCylinderPhi
            (parabolicCylinderZeta t))) airyAi airyAiDeriv
        true (Ici (-1+δ)) ∧ HasCylinderAiryExpansion
        (fun μ t => parabolicCylinderV (-μ^2/2)
        (μ*t*Real.sqrt 2)/(2*Real.sqrt π*(μ:ℂ)^(1/3:ℂ)*g μ*parabolicCylinderPhi
            (parabolicCylinderZeta t) /Gamma (1/2+μ^2/2)))
        airyBi airyBiDeriv false (Ici (-1+δ)) ∧
        HasCylinderAiryExpansion
        (fun μ t => parabolicCylinderVDeriv (-μ^2/2)
        (μ*t*Real.sqrt 2)/(Real.sqrt (2*π)*(μ:ℂ)^(2/3:ℂ)*g μ/parabolicCylinderPhi
            (parabolicCylinderZeta t) /Gamma (1/2+μ^2/2)))
        airyBi airyBiDeriv true (Ici (-1+δ)) := by
  sorry

/-- Real zero counted in descending order; existence and finiteness are separate assertions. -/
@[expose]
def parabolicCylinderDescendingZero (a : ℝ) (isDeriv : Bool) (s : ℕ) : ℝ :=
  Classical.epsilon (fun x : ℝ =>
      let F : ℝ → ℂ:=if isDeriv then fun x => parabolicCylinderUDeriv a x
        else fun x => parabolicCylinderU a x
      F x=0 ∧
      ({y : ℝ | x < y ∧ F y=0}:Set ℝ).ncard=s-1)

set_option maxHeartbeats 800000 in
/-- For each `s ≥ 1` and all sufficiently large `μ`, the `s`-th largest real zero `x` of `U(-μ²/2,
·)` (of `U'(-μ²/2, ·)` when `isDeriv`) exists: `x` is a zero, the set of larger real zeros is finite
and has exactly `s - 1` elements. -/
theorem parabolicCylinderDescendingZero_eventually (s : ℕ) (hs : 0 < s) (isDeriv : Bool) :
    ∀ᶠ μ : ℝ in atTop, let x:=parabolicCylinderDescendingZero (-μ^2/2) isDeriv s;
        let F : ℝ → ℂ:=if isDeriv then fun x => parabolicCylinderUDeriv (-μ^2/2) x
          else fun x => parabolicCylinderU (-μ^2/2) x
        F x=0 ∧ Set.Finite {y : ℝ | x < y ∧ F y=0} ∧ ({y : ℝ | x < y ∧ F y=0}:Set ℝ).ncard=s-1 := by
  have hmany : ∀ᶠ μ : ℝ in atTop, ∃ z : Fin s → ℝ, StrictMono z ∧
      (∀ j, 0 < z j) ∧ ∀ j,
        (if isDeriv then parabolicCylinderUDeriv ((-μ^2/2:ℝ):ℂ) (z j)
          else parabolicCylinderU ((-μ^2/2:ℝ):ℂ) (z j)) = 0 := by
    cases isDeriv
    · exact CylinderRealZeros.eventually_strictMono_positive_zeros s
    · exact CylinderRealZeros.eventually_strictMono_positive_derivative_zeros s
  filter_upwards [hmany] with μ hμ
  let F : ℝ → ℂ := if isDeriv then fun x => parabolicCylinderUDeriv ((-μ^2/2:ℝ):ℂ) x
    else fun x => parabolicCylinderU ((-μ^2/2:ℝ):ℂ) x
  have hfin : {x : ℝ | 0 < x ∧ F x = 0}.Finite := by
    cases isDeriv
    · exact CylinderRealZeros.finite_zeros_Ioi (-μ^2/2) 0
    · exact CylinderRealZeros.finite_derivative_zeros_Ioi (-μ^2/2) 0
  let f := hfin.toFinset
  let e := f.orderEmbOfFin rfl
  have he : ∀ j, 0 < e j ∧ F (e j) = 0 := by
    intro j
    exact hfin.mem_toFinset.mp (f.orderEmbOfFin_mem rfl j)
  have hcard : s ≤ f.card := by
    obtain ⟨z, hz, hzpos, hz0⟩ := hμ
    have hmem : ∀ j, z j ∈ f := by
      intro j
      refine hfin.mem_toFinset.mpr ⟨hzpos j, ?_⟩
      simpa only [F, ite_apply] using hz0 j
    have h := Finset.card_le_card_of_injOn z (s := Finset.univ)
      (fun j _ => hmem j) hz.injective.injOn
    simpa using h
  let i : Fin f.card := ⟨f.card-s, by omega⟩
  have hset : {y : ℝ | e i < y ∧ F y = 0} = e '' Set.Ioi i := by
    ext y
    constructor
    · intro hy
      have hyf : y ∈ f := hfin.mem_toFinset.mpr ⟨(he i).1.trans hy.1, hy.2⟩
      have hyr : y ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hyf
      obtain ⟨j, rfl⟩ := hyr
      exact ⟨j, e.lt_iff_lt.mp hy.1, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨e.strictMono hj, (he j).2⟩
  have htcard : ({y : ℝ | e i < y ∧ F y = 0} : Set ℝ).ncard = s-1 := by
    rw [hset, Set.ncard_image_of_injective _ e.injective]
    rw [← Finset.coe_Ioi, Set.ncard_coe_finset, Fin.card_Ioi]
    dsimp [i]
    omega
  have hex : ∃ x : ℝ, F x = 0 ∧ ({y : ℝ | x < y ∧ F y=0} : Set ℝ).ncard=s-1 :=
    ⟨e i, (he i).2, htcard⟩
  have hchosen := Classical.epsilon_spec hex
  have htopfin : Set.Finite {y : ℝ | parabolicCylinderDescendingZero (-μ^2/2) isDeriv s < y ∧ F y=0}
      := by
    cases isDeriv
    · exact CylinderRealZeros.finite_zeros_Ioi (-μ^2/2) (parabolicCylinderDescendingZero (-μ^2/2)
        false s)
    · exact CylinderRealZeros.finite_derivative_zeros_Ioi (-μ^2/2)
          (parabolicCylinderDescendingZero (-μ^2/2) true s)
  have hparam : -(μ:ℂ)^2/2 = ((-μ^2/2:ℝ):ℂ) := by push_cast; ring
  dsimp only
  rw [hparam]
  exact ⟨hchosen.1, htopfin, hchosen.2⟩

/-- The first correction in the cylinder turning-point zero expansion, defined by its removable
limit in the uniform zeta coordinate. -/
@[expose,
  dlmf 12.11.E6]
def parabolicCylinderZeroP1 (ζ : ℝ) : ℝ :=
  limUnder (𝓝[≠] ζ) (fun u : ℝ => let t:=parabolicCylinderInverseZeta u;
      (t^3-6*t)/(24*(t^2-1)^2)+5/(48*Real.sqrt ((t^2-1)*u^3)))

namespace TurningPointCorrection

/-- The correctionNumerator `25(t²-1)³ - 8w³(t³-6t)²` of the rationalized correction `p₁`. -/
private noncomputable def correctionNumerator (t w : ℝ) : ℝ :=
  25 * (t ^ 2 - 1) ^ 3 - 8 * w ^ 3 * (t ^ 3 - 6 * t) ^ 2

/-- The Taylor polynomial of the inverse coordinate in `w = 2^{-1/3} ζ` (DLMF 12.10.41). -/
private noncomputable def inverseTaylorPoly (w : ℝ) : ℝ :=
  1 + w - w^2/10 + 11*w^3/350 - 823*w^4/63000 + 150653*w^5/24255000

/-- The correctionQuotient of the correctionNumerator at the Taylor polynomial by `w⁵`. -/
private noncomputable def correctionQuotient (w : ℝ) : ℝ :=
    (1728/7) + (3712/21)*w^1 + (-1002112/13475)*w^2 + (-2161107/134750)*w^3 +
    (228666223/63669375)*w^4 + (555213691/463050000)*w^5 + (588111225613/490254187500)*w^6 +
    (-341688638033593/264737261250000)*w^7 + (22429632839239/137271172500000)*w^8 +
    (-164667500237771/5147668968750000)*w^9 + (610956284314975603/47564461271250000000)*w^10 +
    (26945363170789489/26755009465078125000)*w^11 +
    (-231636322447721917841/34246412115300000000000)*w^12 +
    (1644767009696853737161/599312212017750000000000)*w^13 +
    (-363236069299367072701/332951228898750000000000)*w^14 +
    (18352351718154466193957161/41532336292830075000000000000)*w^15 +
    (-5511477075149042700797/32962171660976250000000000)*w^16 +
    (79403079741547397095557293/1661293451713203000000000000000)*w^17 +
    (-4620947869600647806758567/330370856874784687500000000000)*w^18 +
    (7104188250656093811868377193/1794196927850259240000000000000000)*w^19 +
    (-4098520492596903262336403250289/4029467267130373876500000000000000000)*w^20 +
    (1785158828775922358496065911087/8058934534260747753000000000000000000)*w^21 +
    (-500543967190203721890332163589/10073668167825934691250000000000000000)*w^22 +
    (14585447648391149093041053615689/1410313543495630856775000000000000000000)*w^23 +
    (-6546053606780987953593189854719/3525783858739077141937500000000000000000)*w^24 +
    (251520449221824601184543709482801/904951190409696466430625000000000000000000)*w^25 +
    (-17799326581760567286877927211/400657256674895129765625000000000000000)*w^26 +
    (63868800060132355615865329739/11018074558559616068554687500000000000000)*w^27 +
    (-11691405024859197777153049235929/25451752230272713118361328125000000000000000)*w^28

/-- The difference correctionQuotient of the correctionNumerator in its first argument. -/
private noncomputable def correctionDiffQuotient (t s w : ℝ) : ℝ :=
  -8*s^5*w^3 + 25*s^5 - 8*s^4*t*w^3 + 25*s^4*t - 8*s^3*t^2*w^3 + 25*s^3*t^2 + 96*s^3*w^3
    - 75*s^3 - 8*s^2*t^3*w^3 + 25*s^2*t^3 + 96*s^2*t*w^3 - 75*s^2*t - 8*s*t^4*w^3 + 25*s*t^4
    + 96*s*t^2*w^3 - 75*s*t^2 - 288*s*w^3 + 75*s - 8*t^5*w^3 + 25*t^5 + 96*t^3*w^3 - 75*t^3
    - 288*t*w^3 + 75*t

/-- The correctionNumerator vanishes to fifth order at the Taylor polynomial. -/
private theorem correctionNumerator_inverseTaylorPoly (w : ℝ) :
    correctionNumerator (inverseTaylorPoly w) w = w ^ 5 * correctionQuotient w := by
  unfold correctionNumerator inverseTaylorPoly correctionQuotient; ring

/-- The correctionNumerator is Lipschitz in its first argument through `correctionDiffQuotient`. -/
private theorem correctionNumerator_sub (t s w : ℝ) :
    correctionNumerator t w - correctionNumerator s w = (t - s) * correctionDiffQuotient t s w := by
  unfold correctionNumerator correctionDiffQuotient; ring

/-- The correctionQuotient `(T(w) - 1)/w` of the Taylor polynomial. -/
private noncomputable def inverseTaylorQuotient (w : ℝ) : ℝ :=
  1 - w/10 + 11*w^2/350 - 823*w^3/63000 + 150653*w^4/24255000

/-- `T(w) - 1 = w Q(w)`. -/
private theorem inverseTaylorPoly_sub_one (w : ℝ) :
    inverseTaylorPoly w - 1 = w * inverseTaylorQuotient w := by
  unfold inverseTaylorPoly inverseTaylorQuotient; ring

/-- The scale `k = 2^{-1/3}` of the variable `w = k ζ` of the Taylor polynomial. -/
private noncomputable def taylorScale : ℝ := (2:ℝ)^(-1/3:ℝ)

/-- `k³ = 1/2` for the scale `k = 2^{-1/3}`. -/
private theorem taylorScale_pow_three : taylorScale ^ 3 = 1/2 := by
  rw [taylorScale, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- `k u → 0` as `u → 0`, `u ≠ 0`. -/
private theorem tendsto_taylorScale_mul :
    Tendsto (fun u : ℝ => taylorScale * u) (𝓝[≠] 0) (𝓝 0) := by
  simpa using ((by fun_prop : Continuous fun u : ℝ => taylorScale * u).tendsto (0:ℝ)).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))

/-- Off the turning point the correction `p₁` is continuous: away from `ζ = 0` the inverse
coordinate is differentiable and `t² - 1 = d² ζ` does not vanish. -/
private theorem continuousAt_correction {ζ : ℝ} (hζ : -(3*π/4)^(2/3:ℝ) < ζ) (hz : ζ ≠ 0) :
    ContinuousAt (fun u : ℝ => let t := parabolicCylinderInverseZeta u;
      (t^3-6*t)/(24*(t^2-1)^2)+5/(48*Real.sqrt ((t^2-1)*u^3))) ζ := by
  set t : ℝ → ℝ := parabolicCylinderInverseZeta
  obtain ⟨d, hd, hdz, hder⟩ := CylinderTurningPoint.hasDerivAt_inverse hζ hz
  have hc := hder.continuousAt
  have hz2 : 0 < ζ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hz))
  have h1 : t ζ ^ 2 - 1 ≠ 0 := by
    rw [← hdz]; exact mul_ne_zero (pow_ne_zero _ hd.ne') hz
  have h2 : Real.sqrt ((t ζ ^ 2 - 1) * ζ ^ 3) ≠ 0 := by
    rw [← hdz]
    refine (Real.sqrt_pos.mpr ?_).ne'
    have : d ^ 2 * ζ * ζ ^ 3 = d ^ 2 * (ζ ^ 2) ^ 2 := by ring
    rw [this]; positivity
  dsimp only
  refine ContinuousAt.add ?_ ?_
  · exact ((hc.pow 3).sub (continuousAt_const.mul hc)).div
      (continuousAt_const.mul (((hc.pow 2).sub continuousAt_const).pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1))
  · exact continuousAt_const.div (continuousAt_const.mul
      (Real.continuous_sqrt.continuousAt.comp
        (((hc.pow 2).sub continuousAt_const).mul (continuousAt_id.pow 3))))
      (mul_ne_zero (by norm_num) h2)

/-- The remainder `t(u) - T(k u)` of the Taylor polynomial of the inverse coordinate is
`O(u⁶)`, so it is `o(u^m)` at `u = 0` for every `m ≤ 5` (DLMF 12.10.41). -/
private theorem tendsto_inverseRemainder_div_pow {m : ℕ} (hm : m ≤ 5) :
    Tendsto (fun u => (parabolicCylinderInverseZeta u - inverseTaylorPoly (taylorScale * u)) /
      u ^ m) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := parabolicCylinderInverseZeta_taylor.bound
  have heb : ∀ᶠ u in 𝓝 (0:ℝ), |parabolicCylinderInverseZeta u -
      inverseTaylorPoly (taylorScale * u)| ≤ C * |u| ^ 6 := by
    filter_upwards [hC] with u hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hu
    exact hu
  have hb : Tendsto (fun u : ℝ => C * |u| ^ (6 - m)) (𝓝[≠] 0) (𝓝 0) := by
    have := ((by fun_prop : Continuous fun u : ℝ => C * |u| ^ (6 - m)).tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [show 6 - m ≠ 0 by omega] using this
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [heb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hu0
  have hu0 : u ≠ 0 := hu0
  rw [Real.norm_eq_abs, abs_div, abs_pow, div_le_iff₀ (pow_pos (abs_pos.mpr hu0) _)]
  calc _ ≤ C * |u| ^ 6 := hu
    _ = C * |u| ^ (6 - m) * |u| ^ m := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

/-- `T(k u) → 1` as `u → 0`, `u ≠ 0`. -/
private theorem tendsto_inverseTaylorPoly :
    Tendsto (fun u => inverseTaylorPoly (taylorScale * u)) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
  have hT : Continuous inverseTaylorPoly := by unfold inverseTaylorPoly; fun_prop
  simpa [Function.comp_def, inverseTaylorPoly] using (hT.tendsto 0).comp tendsto_taylorScale_mul

/-- The inverse coordinate tends to the turning point: `t(u) → 1` as `u → 0`. -/
private theorem tendsto_inverseZeta_nhdsNE_zero :
    Tendsto parabolicCylinderInverseZeta (𝓝[≠] 0) (𝓝 1) := by
  have h0 := tendsto_inverseRemainder_div_pow (m := 0) (by norm_num)
  simp only [pow_zero, div_one] at h0
  have := tendsto_inverseTaylorPoly.add h0
  rw [add_zero] at this
  exact this.congr' (Eventually.of_forall fun u => by simp)

/-- `(t(u)² - 1)/u → 2k` as `u → 0`, with `k = 2^{-1/3}` the slope of the inverse coordinate. -/
private theorem tendsto_inverseZeta_sq_sub_one_div :
    Tendsto (fun u => (parabolicCylinderInverseZeta u ^ 2 - 1) / u) (𝓝[≠] 0)
      (𝓝 (2 * taylorScale)) := by
  set t : ℝ → ℝ := parabolicCylinderInverseZeta
  have hQ : Continuous inverseTaylorQuotient := by unfold inverseTaylorQuotient; fun_prop
  have hq1 : Tendsto (fun u => (t u - 1) / u) (𝓝[≠] 0) (𝓝 taylorScale) := by
    have h1 : Tendsto (fun u => taylorScale * inverseTaylorQuotient (taylorScale * u))
        (𝓝[≠] (0:ℝ)) (𝓝 taylorScale) := by
      have := ((hQ.tendsto 0).comp tendsto_taylorScale_mul).const_mul taylorScale
      simpa [Function.comp_def, inverseTaylorQuotient] using this
    have := h1.add (tendsto_inverseRemainder_div_pow (m := 1) (by norm_num))
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu : u ≠ 0 := hu
    have h := inverseTaylorPoly_sub_one (taylorScale * u)
    rw [pow_one, eq_div_iff hu, add_mul, div_mul_cancel₀ _ hu]
    linear_combination -h
  have := hq1.mul (tendsto_inverseZeta_nhdsNE_zero.add_const 1)
  rw [show taylorScale * (1 + 1) = 2 * taylorScale by ring] at this
  refine this.congr' (Eventually.of_forall fun u => ?_)
  simp only
  ring

/-- The rationalized correctionNumerator divided by `u⁵` has a finite limit at the turning point:
it vanishes to fifth order at the Taylor polynomial and is Lipschitz in its first argument. -/
private theorem tendsto_correctionNumerator_div_pow_five :
    Tendsto (fun u => correctionNumerator (parabolicCylinderInverseZeta u) (taylorScale * u) /
      u ^ 5) (𝓝[≠] 0) (𝓝 (taylorScale ^ 5 * correctionQuotient 0 +
        0 * correctionDiffQuotient 1 1 0)) := by
  have hP : Continuous correctionQuotient := by unfold correctionQuotient; fun_prop
  have hRc : Continuous (fun p : ℝ × ℝ × ℝ => correctionDiffQuotient p.1 p.2.1 p.2.2) := by
    unfold correctionDiffQuotient; fun_prop
  have hR := (hRc.tendsto (1, 1, 0)).comp (tendsto_inverseZeta_nhdsNE_zero.prodMk_nhds
    (tendsto_inverseTaylorPoly.prodMk_nhds tendsto_taylorScale_mul))
  have hPt := ((hP.tendsto 0).comp tendsto_taylorScale_mul).const_mul (taylorScale ^ 5)
  refine (hPt.add ((tendsto_inverseRemainder_div_pow le_rfl).mul hR)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu : u ≠ 0 := hu
  have h1 := correctionNumerator_sub (parabolicCylinderInverseZeta u)
    (inverseTaylorPoly (taylorScale * u)) (taylorScale * u)
  rw [correctionNumerator_inverseTaylorPoly] at h1
  simp only [Function.comp_apply]
  field_simp
  linear_combination -h1

/-- The rationalized form of the correction near the turning point: for `u ≠ 0` in the domain
with `0 < t(u) < 2`, the correction equals the correctionNumerator over `u⁵` divided by
`48 d⁴ (5 d³ - 2(t³ - 6t))`, where `d = √((t² - 1)/u)`. -/
private theorem correction_eq_correctionNumerator_div {u : ℝ} (hu : u ≠ 0)
    (hu1 : -(3*π/4)^(2/3:ℝ) < u)
    (htu : parabolicCylinderInverseZeta u ∈ Ioo (0:ℝ) 2) :
    (correctionNumerator (parabolicCylinderInverseZeta u) (taylorScale * u) / u ^ 5) /
      (48 * Real.sqrt ((parabolicCylinderInverseZeta u ^ 2 - 1) / u) ^ 4 *
        (5 * Real.sqrt ((parabolicCylinderInverseZeta u ^ 2 - 1) / u) ^ 3 -
          2 * (parabolicCylinderInverseZeta u ^ 3 - 6 * parabolicCylinderInverseZeta u))) =
      (parabolicCylinderInverseZeta u ^ 3 - 6 * parabolicCylinderInverseZeta u) /
        (24 * (parabolicCylinderInverseZeta u ^ 2 - 1) ^ 2) +
      5 / (48 * Real.sqrt ((parabolicCylinderInverseZeta u ^ 2 - 1) * u ^ 3)) := by
  set t : ℝ → ℝ := parabolicCylinderInverseZeta
  obtain ⟨d, hd, hdz, -⟩ := CylinderTurningPoint.hasDerivAt_inverse hu1 hu
  have hsqd : Real.sqrt ((t u ^ 2 - 1) / u) = d := by
    rw [← hdz, mul_div_assoc, div_self hu, mul_one, Real.sqrt_sq hd.le]
  have hsq3 : Real.sqrt ((t u ^ 2 - 1) * u ^ 3) = d * u ^ 2 := by
    rw [← hdz, show d ^ 2 * u * u ^ 3 = (d * u ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hX0 : t u ^ 3 - 6 * t u < 0 := by
    obtain ⟨h0, h2⟩ := htu
    nlinarith
  have hNd : correctionNumerator (t u) (taylorScale * u) =
      25 * (d ^ 2 * u) ^ 3 - 4 * u ^ 3 * (t u ^ 3 - 6 * t u) ^ 2 := by
    unfold correctionNumerator; rw [← hdz]
    linear_combination (-8 * u ^ 3 * (t u ^ 3 - 6 * t u) ^ 2) * taylorScale_pow_three
  rw [hsqd, hsq3, hNd, ← hdz]
  have h5 : 5 * d ^ 3 - 2 * (t u ^ 3 - 6 * t u) ≠ 0 := by
    have : 0 < d ^ 3 := by positivity
    linarith
  generalize t u ^ 3 - 6 * t u = X at h5 ⊢
  have hnum : 25 * (d ^ 2 * u) ^ 3 - 4 * u ^ 3 * X ^ 2 =
      (5 * d ^ 3 - 2 * X) * (u ^ 3 * (5 * d ^ 3 + 2 * X)) := by ring
  rw [hnum, div_div, show u ^ 5 * (48 * d ^ 4 * (5 * d ^ 3 - 2 * X)) =
    (5 * d ^ 3 - 2 * X) * (u ^ 5 * (48 * d ^ 4)) by ring, mul_div_mul_left _ _ h5]
  field_simp
  ring

end TurningPointCorrection

open TurningPointCorrection in
/-- DLMF 12.11.6: for `ζ > -(3π/4)^{2/3}`, `p₁(ζ)` is the limit as `u → ζ`, `u ≠ ζ`, of `(t³ -
6t)/(24(t² - 1)²) + 5/(48 √((t² - 1)u³))` with `t = t(u)`, which gives the value at the removable
singularity `ζ = 0`. -/
@[dlmf 12.11.E6]
theorem parabolicCylinderZeroP1_limit {ζ : ℝ} (hζ : -(3*π/4)^(2/3:ℝ) < ζ) :
    Tendsto (fun u : ℝ => let t:=parabolicCylinderInverseZeta u;
        (t^3-6*t)/(24*(t^2-1)^2)+5/(48*Real.sqrt ((t^2-1)*u^3))) (𝓝[≠] ζ) (𝓝
            (parabolicCylinderZeroP1 ζ)) := by
  suffices h : ∃ L, Tendsto (fun u : ℝ => let t:=parabolicCylinderInverseZeta u;
      (t^3-6*t)/(24*(t^2-1)^2)+5/(48*Real.sqrt ((t^2-1)*u^3))) (𝓝[≠] ζ) (𝓝 L) by
    obtain ⟨L, hL⟩ := h
    have : parabolicCylinderZeroP1 ζ = L := hL.limUnder_eq
    rw [this]; exact hL
  rcases ne_or_eq ζ 0 with hz | rfl
  · exact ⟨_, (continuousAt_correction hζ hz).tendsto.mono_left nhdsWithin_le_nhds⟩
  -- the turning point
  set t : ℝ → ℝ := parabolicCylinderInverseZeta
  have ht1 : Tendsto t (𝓝[≠] 0) (𝓝 1) := tendsto_inverseZeta_nhdsNE_zero
  have hsq := (Real.continuous_sqrt.tendsto _).comp tendsto_inverseZeta_sq_sub_one_div
  have hX : Tendsto (fun u => t u ^ 3 - 6 * t u) (𝓝[≠] 0) (𝓝 (-5)) := by
    have := (ht1.pow 3).sub (ht1.const_mul 6)
    norm_num at this
    exact this
  set m : ℝ := Real.sqrt (2 * taylorScale)
  have hm0 : 0 < m := Real.sqrt_pos.mpr (by unfold taylorScale; positivity)
  have hden : Tendsto (fun u => 48 * Real.sqrt ((t u ^ 2 - 1) / u) ^ 4 *
      (5 * Real.sqrt ((t u ^ 2 - 1) / u) ^ 3 - 2 * (t u ^ 3 - 6 * t u))) (𝓝[≠] 0)
      (𝓝 (48 * m ^ 4 * (5 * m ^ 3 - 2 * (-5)))) :=
    ((hsq.pow 4).const_mul 48).mul (((hsq.pow 3).const_mul 5).sub (hX.const_mul 2))
  have hdne : 48 * m ^ 4 * (5 * m ^ 3 - 2 * (-5)) ≠ 0 := by
    have : 0 < 5 * m ^ 3 - 2 * (-5) := by have := pow_pos hm0 3; linarith
    exact mul_ne_zero (by positivity) this.ne'
  refine ⟨_, (tendsto_correctionNumerator_div_pow_five.div hden hdne).congr' ?_⟩
  have hnb : -(3*π/4)^(2/3:ℝ) < (0:ℝ) := by
    have : 0 < (3*π/4)^(2/3:ℝ) := by positivity
    linarith
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hnb),
    ht1.eventually (Ioo_mem_nhds (show (0:ℝ) < 1 by norm_num) (show (1:ℝ) < 2 by norm_num))]
    with u hu hu1 htu
  exact correction_eq_correctionNumerator_div hu hu1 htu

/-- DLMF 12.11.4–12.11.5: there are coefficient functions `p_j` with `p₀ = t(ζ)` and `p₁` of 12.11.6
such that the `s`-th largest zero of `U(-μ²/2, ·)` satisfies `a_s/(√2 μ) ~ ∑_j p_j(μ^{-4/3}
a_s)/μ^{4j}` as `μ → ∞`, with `a_s` the `s`-th zero of `Ai` and remainder `O(μ^{-4N})` after `N`
terms. -/
@[dlmf 12.11.E4, dlmf 12.11.E5]
theorem parabolicCylinderU_real_zeros_expansion  :
    ∃ p : ℕ → ℝ → ℝ, p 0=parabolicCylinderInverseZeta ∧ p 1=parabolicCylinderZeroP1 ∧ ∀ s : ℕ, 0 < s
        → ∀ N : ℕ,
        (fun μ : ℝ => parabolicCylinderDescendingZero (-μ^2/2) false s/(Real.sqrt 2*μ)-∑ j ∈
            Finset.range N,
        p j (μ^(-4/3:ℝ)*airyAiZero s)/(μ^(4*j))) =O[atTop] (fun μ : ℝ => μ^(-(4*N:ℝ))) := by
  sorry

/-- DLMF 12.11.7–12.11.8: there are coefficient functions `p_j` with `p₀ = t(ζ)` such that the
`s`-th largest zero of `U'(-μ²/2, ·)` satisfies `a'_s/(√2 μ) ~ ∑_j p_j(μ^{-4/3} a'_s)/μ^{4j}` as `μ
→ ∞`, with `a'_s` the `s`-th zero of `Ai'` and remainder `O(μ^{-4N})` after `N` terms. -/
@[dlmf 12.11.E7, dlmf 12.11.E8]
theorem parabolicCylinderUDeriv_real_zeros_expansion  :
    ∃ p : ℕ → ℝ → ℝ, p 0=parabolicCylinderInverseZeta ∧ ∀ s : ℕ, 0 < s → ∀ N : ℕ,
        (fun μ : ℝ => parabolicCylinderDescendingZero (-μ^2/2) true s/(Real.sqrt 2*μ)-∑ j ∈
            Finset.range N,
        p j (μ^(-4/3:ℝ)*airyAiDerivZero s)/(μ^(4*j))) =O[atTop] (fun μ : ℝ => μ^(-(4*N:ℝ))) := by
  sorry

/-- The coefficients of the expansion of the largest real zero of `U(-μ²/2, x)` in powers of
`μ^{-4/3}` (DLMF 12.11.9), defined as the successive limits (`DLMF.Core.asymptoticCoeff`) of the
normalized zero `a₁(-μ²/2)/(√2 μ)` written in the variable `v = μ^{2/3}`. Where one of these limits
does not exist the value is a junk value; `parabolicCylinderFirstZero_expansion` asserts that the
expansion with
these coefficients holds. -/
@[expose,
  dlmf 12.11.E9]
def parabolicCylinderFirstZeroCoeff (k : ℕ) : ℂ :=
  asymptoticCoeff (fun v : ℝ =>
      ((parabolicCylinderDescendingZero (-v^3/2) false 1/(Real.sqrt 2*v^(3/2:ℝ)):ℝ):ℂ)) (2*k)

/-- DLMF 12.11.9: the largest zero `a₁` of `U(-μ²/2, ·)` satisfies `a₁/(√2 μ) ~ ∑_j cⱼ μ^{-4j/3}` as
`μ → ∞`, with the coefficients `cⱼ = parabolicCylinderFirstZeroCoeff j` and remainder `O(μ^{-4N/3})`
after `N`
terms. -/
@[dlmf 12.11.E9]
theorem parabolicCylinderFirstZero_expansion (N : ℕ) :
    (fun μ : ℝ => (parabolicCylinderDescendingZero (-μ^2/2) false 1/(Real.sqrt 2*μ):ℂ)-∑ j ∈
        Finset.range N,
        parabolicCylinderFirstZeroCoeff j*(μ:ℂ)^(-4*(j:ℂ)/3)) =O[atTop] (fun μ : ℝ =>
            μ^(-4*(N:ℝ)/3)) := by
  sorry

/-- `t(ζ) → 1` as `ζ → 0`, from DLMF 12.10.41. -/
private theorem tendsto_parabolicCylinderInverseZeta_zero : Tendsto parabolicCylinderInverseZeta (𝓝
    0) (𝓝 1) := by
  have h := parabolicCylinderInverseZeta_taylor.trans_tendsto
    (by simpa using ((continuous_pow 6).tendsto (0 : ℝ)))
  have hp : Tendsto (fun ζ : ℝ => let w := 2^(-1/3:ℝ)*ζ;
      (1+w-w^2/10+11*w^3/350-823*w^4/63000+150653*w^5/24255000)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun ζ : ℝ => let w := 2^(-1/3:ℝ)*ζ;
      (1+w-w^2/10+11*w^3/350-823*w^4/63000+150653*w^5/24255000)) := by
      simp only; fun_prop
    simpa using hc.tendsto 0
  simpa using h.add hp

/-- The leading coefficient of DLMF 12.11.9 is `1`, and all coefficients are real. This is weaker
than DLMF, which prints decimal values of the coefficients (numerical results, out of scope);
the substantive content, the existence of the expansion, is `parabolicCylinderFirstZero_expansion`,
and the
realness claim is nearly definitional, since `parabolicCylinderFirstZeroCoeff` is a limit of a
real-valued
function cast to `ℂ`. -/
@[dlmf 12.11.E9]
theorem parabolicCylinderFirstZero_coefficients :
    parabolicCylinderFirstZeroCoeff 0 = 1 ∧ ∀ k : ℕ, (parabolicCylinderFirstZeroCoeff k).im = 0 :=
        by
  set F : ℝ → ℝ := fun μ => parabolicCylinderDescendingZero (-μ^2/2) false 1 / (Real.sqrt 2 * μ)
      with hF
  have hcpow (μ : ℝ) (hμ : 0 < μ) (j : ℕ) :
      (μ : ℂ) ^ (-4 * (j : ℂ) / 3) = ((μ ^ (-4 * (j : ℝ) / 3) : ℝ) : ℂ) := by
    rw [ofReal_cpow hμ.le]; push_cast; ring_nf
  have hexp (N : ℕ) : ∀ᶠ μ : ℝ in atTop,
      (parabolicCylinderDescendingZero (-μ^2/2) false 1/(Real.sqrt 2*μ):ℂ) - ∑ j ∈ Finset.range N,
        parabolicCylinderFirstZeroCoeff j * (μ:ℂ)^(-4*(j:ℂ)/3) =
      ((F μ : ℝ) : ℂ) - ∑ j ∈ Finset.range N,
        parabolicCylinderFirstZeroCoeff j * ((μ ^ (-4 * (j : ℝ) / 3) : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_atTop 0] with μ hμ
    simp only [hF, hcpow μ hμ]
    push_cast; rfl
  have him (N : ℕ) : (fun μ : ℝ => ∑ j ∈ Finset.range N,
      (parabolicCylinderFirstZeroCoeff j).im * μ ^ (-4 * (j : ℝ) / 3)) =O[atTop]
      (fun μ : ℝ => μ ^ (-4 * (N : ℝ) / 3)) := by
    have h := parabolicCylinderFirstZero_expansion N
    refine IsBigO.trans ?_ h
    refine (IsBigO.of_bound 1 ?_)
    filter_upwards [hexp N] with μ hμ
    rw [hμ, one_mul, Real.norm_eq_abs]
    refine le_trans (le_of_eq ?_) (abs_im_le_norm _)
    simp [Complex.im_sum, mul_im, ofReal_im, ofReal_re, abs_neg]
  have hpow0 : Tendsto (fun μ : ℝ => μ ^ (-4 / 3 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (y := 4/3) (by norm_num)).congr fun μ => by norm_num
  refine ⟨?_, fun k => ?_⟩
  · have h1 := (parabolicCylinderFirstZero_expansion 1).trans_tendsto (by simpa using hpow0)
    have hc : Tendsto (fun μ : ℝ => ((F μ : ℝ) : ℂ)) atTop (𝓝 (parabolicCylinderFirstZeroCoeff 0))
        := by
      have := h1.add_const (parabolicCylinderFirstZeroCoeff 0)
      simp only [zero_add] at this
      refine this.congr' ?_
      filter_upwards [hexp 1] with μ hμ
      rw [hμ]; simp
    obtain ⟨p, hp0, -, hp⟩ := parabolicCylinderU_real_zeros_expansion
    have h2 := (hp 1 one_pos 1).trans_tendsto (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 4)
      |>.congr fun μ => by norm_num)
    simp only [Finset.sum_range_one, hp0, mul_zero, pow_zero, div_one] at h2
    have h3 : Tendsto (fun μ : ℝ => parabolicCylinderInverseZeta (μ ^ (-4/3:ℝ) * airyAiZero 1))
        atTop (𝓝 1) :=
      tendsto_parabolicCylinderInverseZeta_zero.comp (by simpa using hpow0.mul_const (airyAiZero 1))
    have h4 : Tendsto F atTop (𝓝 1) := by
      simpa [hF] using h2.add h3
    have h5 : Tendsto (fun μ : ℝ => ((F μ : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      (continuous_ofReal.tendsto 1).comp h4
    exact tendsto_nhds_unique hc (by simpa using h5)
  · induction k using Nat.strong_induction_on with
    | _ k ih =>
    have h := him (k + 1)
    have hz (μ : ℝ) : ∑ j ∈ Finset.range k, (parabolicCylinderFirstZeroCoeff j).im * μ ^ (-4 * (j :
        ℝ) / 3)
        = 0 := Finset.sum_eq_zero fun j hj => by rw [ih j (Finset.mem_range.mp hj), zero_mul]
    simp only [Finset.sum_range_succ, hz, zero_add] at h
    have h' := h.mul (isBigO_refl (fun μ : ℝ => μ ^ (4 * (k : ℝ) / 3)) atTop)
    have h'' : (fun _ : ℝ => (parabolicCylinderFirstZeroCoeff k).im) =O[atTop]
        (fun μ : ℝ => μ ^ (-4 / 3 : ℝ)) := by
      refine (h'.congr' ?_ ?_)
      · filter_upwards [eventually_gt_atTop 0] with μ hμ
        rw [mul_assoc, ← Real.rpow_add hμ]; ring_nf; simp
      · filter_upwards [eventually_gt_atTop 0] with μ hμ
        rw [← Real.rpow_add hμ]; push_cast; ring_nf
    exact tendsto_nhds_unique (h''.trans_tendsto hpow0) tendsto_const_nhds |>.symm

end DLMF.Confluent
