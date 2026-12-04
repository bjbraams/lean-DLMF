/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.GeneralizedHypergeometric.TransformationGroups
public import DLMF.GeneralizedHypergeometric.FiniteTransformationGroups
public import Mathlib.Algebra.Field.ZMod

/-!
# Whipple coordinates and the full terminating transformation action

Rao–Lakshminarayanan, *Generalized Hypergeometric Functions* (2018),
§§4.1–4.2, (4.6)–(4.95). The normalized functions use entire reciprocal
Gamma factors; statements distinguish convergence and exceptional parameters.

## Main results

* `alpha_def`: The explicit triangular coordinate, RL-4.05
* `beta_def`: The explicit pair coordinate, RL-4.05
* `upper_def`: The explicit upper parameter multiset, RL-4.05
* `lower_def`: The explicit lower parameter multiset, RL-4.05
* `positive_def`: The Gamma normalization of the positive function, RL-4.05
* `negative_def`: The negative function is the coordinate sign reversal, RL-4.05
* `parameterExcess_upper_lower`: The excess in a positive Whipple arrangement, Rao–Lakshminarayanan
  RL-4.05
* `positive_eq_of_same_first`
* `arrangement_def`: The six fixed arrangements used in RL-4.06
* `terminatingFactor_def`: The explicit Gamma products in the six terminating relations, RL-4.06
* `terminating_relations`: The six normalized terminating Whipple functions agree with the
  prescribed sign, Rao–Lakshminarayanan (4.36)–(4.56), RL-4.06
* `epsilon_def`: The defining sign character, RL-4.10
-/

public noncomputable section
open Complex Finset
namespace DLMF.Hypergeometric.WhippleCoordinates

/-- The triangular Whipple coordinate, Rao–Lakshminarayanan (4.6), RL-4.05. -/
@[expose]
def alpha (r : Fin 6 → ℂ) (i j k : Fin 6) : ℂ := 1 / 2 + r i + r j + r k

/-- The pair Whipple coordinate, Rao–Lakshminarayanan (4.7), RL-4.05. -/
@[expose]
def beta (r : Fin 6 → ℂ) (i j : Fin 6) : ℂ := 1 + r i - r j

/-- The three upper parameters for a chosen arrangement `(l,i,j,k,m,n)`,
Rao–Lakshminarayanan (4.8)–(4.10), RL-4.05. -/
@[expose]
def upper (r : Fin 6 → ℂ) (p : Equiv.Perm (Fin 6)) : Multiset ℂ :=
  {alpha r (p 1) (p 4) (p 5), alpha r (p 2) (p 4) (p 5), alpha r (p 3) (p 4) (p 5)}

/-- The two lower parameters in the same arrangement, RL-4.05. -/
@[expose]
def lower (r : Fin 6 → ℂ) (p : Equiv.Perm (Fin 6)) : Multiset ℂ :=
  {beta r (p 4) (p 0), beta r (p 5) (p 0)}

/-- Whipple's normalized positive function for a chosen arrangement,
Rao–Lakshminarayanan (4.8), RL-4.05. -/
@[expose]
def positive (r : Fin 6 → ℂ) (p : Equiv.Perm (Fin 6)) : ℂ :=
  generalizedHypergeometric (upper r p) (lower r p) 1 /
    (Gamma (alpha r (p 1) (p 2) (p 3)) *
      Gamma (beta r (p 4) (p 0)) * Gamma (beta r (p 5) (p 0)))

/-- The negative Whipple function reverses the signs of the six coordinates,
Rao–Lakshminarayanan (4.9), RL-4.05. -/
@[expose]
def negative (r : Fin 6 → ℂ) (p : Equiv.Perm (Fin 6)) : ℂ := positive (-r) p

/-- The explicit triangular coordinate, RL-4.05. -/
theorem alpha_def (r : Fin 6 → ℂ) (i j k : Fin 6) :
    alpha r i j k = 1 / 2 + r i + r j + r k := rfl

/-- The explicit pair coordinate, RL-4.05. -/
theorem beta_def (r : Fin 6 → ℂ) (i j : Fin 6) : beta r i j = 1 + r i - r j := rfl

/-- The explicit upper parameter multiset, RL-4.05. -/
theorem upper_def (r : Fin 6 → ℂ) (p : Equiv.Perm (Fin 6)) : upper r p =
    {alpha r (p 1) (p 4) (p 5), alpha r (p 2) (p 4) (p 5), alpha r (p 3) (p 4) (p 5)} := rfl

/-- The explicit lower parameter multiset, RL-4.05. -/
theorem lower_def (r : Fin 6 → ℂ) (p : Equiv.Perm (Fin 6)) :
    lower r p = {beta r (p 4) (p 0), beta r (p 5) (p 0)} := rfl

/-- The Gamma normalization of the positive function, RL-4.05. -/
theorem positive_def (r : Fin 6 → ℂ) (p : Equiv.Perm (Fin 6)) :
    positive r p = generalizedHypergeometric (upper r p) (lower r p) 1 /
      (Gamma (alpha r (p 1) (p 2) (p 3)) *
        Gamma (beta r (p 4) (p 0)) * Gamma (beta r (p 5) (p 0))) := rfl

/-- The negative function is the coordinate sign reversal, RL-4.05. -/
theorem negative_def (r : Fin 6 → ℂ) (p : Equiv.Perm (Fin 6)) :
    negative r p = positive (-r) p := rfl

/-- The excess in a positive Whipple arrangement, Rao–Lakshminarayanan RL-4.05. -/
theorem parameterExcess_upper_lower (r : Fin 6 → ℂ) (hr : ∑ i, r i = 0)
    (p : Equiv.Perm (Fin 6)) :
    parameterExcess (upper r p) (lower r p) = alpha r (p 1) (p 2) (p 3) := by
  have hsum : ∑ i, r (p i) = 0 := (Equiv.sum_comp p r).trans hr
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
  -- The expansion of the reindexed sum has the six literal indices.
  change r (p 0) + (r (p 1) + (r (p 2) + (r (p 3) + (r (p 4) + r (p 5))))) = 0 at hsum
  simp only [parameterExcess, upper, lower, alpha, beta, Multiset.insert_eq_cons,
    Multiset.sum_cons, Multiset.sum_singleton]
  linear_combination -2 * hsum

/-- With `∑ r = 0`, the five coordinates other than `s 0` sum to `-r (s 0)`. -/
private theorem sum_succ_eq (r : Fin 6 → ℂ) (hr : ∑ i, r i = 0) (s : Equiv.Perm (Fin 6)) :
    ∑ t : Fin 5, r (s t.succ) = -r (s 0) := by
  have h : ∑ i, r (s i) = 0 := (Equiv.sum_comp s r).trans hr
  rw [Fin.sum_univ_succ] at h
  linear_combination h

/-- The lower parameters of `parameters (r ∘ s ∘ succ)` are the Whipple lower parameters. -/
private theorem thomae_parameters_lower (r : Fin 6 → ℂ) (hr : ∑ i, r i = 0)
    (s : Equiv.Perm (Fin 6)) :
    ThomaeCoordinates.parameters (fun t : Fin 5 => r (s t.succ)) 3 = beta r (s 4) (s 0) ∧
      ThomaeCoordinates.parameters (fun t : Fin 5 => r (s t.succ)) 4 = beta r (s 5) (s 0) := by
  have h := sum_succ_eq r hr s
  constructor
  · simp only [ThomaeCoordinates.parameters, beta, Matrix.cons_val, h]; ring_nf; rfl
  · simp only [ThomaeCoordinates.parameters, beta, Matrix.cons_val, h]; ring_nf; rfl

/-- The excess of `parameters (r ∘ s ∘ succ)` is the Whipple excess. -/
private theorem thomae_parameters_excess (r : Fin 6 → ℂ) (hr : ∑ i, r i = 0)
    (s : Equiv.Perm (Fin 6)) :
    let y : Fin 5 → ℂ := fun t => r (s t.succ)
    ThomaeCoordinates.parameters y 3 + ThomaeCoordinates.parameters y 4 -
      ThomaeCoordinates.parameters y 0 - ThomaeCoordinates.parameters y 1 -
      ThomaeCoordinates.parameters y 2 =
      alpha r (s 1) (s 2) (s 3) := by
  intro y
  have h := sum_succ_eq r hr s
  have h6 : ∑ i, r (s i) = 0 := (Equiv.sum_comp s r).trans hr
  simp only [Fin.sum_univ_six] at h6
  simp only [y, ThomaeCoordinates.parameters, alpha, Matrix.cons_val, h]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 5).succ = 3 from rfl,
    show (3 : Fin 5).succ = 4 from rfl, show (4 : Fin 5).succ = 5 from rfl]
  linear_combination -2 * h6

/-- The positive Whipple function is the Gamma-normalized `₃F₂(1)` of the Thomae coordinates
`r ∘ s ∘ succ`. -/
private theorem positive_eq_thomae (r : Fin 6 → ℂ) (hr : ∑ i, r i = 0)
    (s : Equiv.Perm (Fin 6)) :
    let P := ThomaeCoordinates.parameters (fun t : Fin 5 => r (s t.succ))
    positive r s = generalizedHypergeometric {P 0, P 1, P 2} {P 3, P 4} 1 /
      (Gamma (P 3) * Gamma (P 4) * Gamma (P 3 + P 4 - P 0 - P 1 - P 2)) := by
  intro P
  obtain ⟨h3, h4⟩ := thomae_parameters_lower r hr s
  rw [show P 3 + P 4 - P 0 - P 1 - P 2 = alpha r (s 1) (s 2) (s 3) from
    thomae_parameters_excess r hr s]
  rw [show P 3 = beta r (s 4) (s 0) from h3, show P 4 = beta r (s 5) (s 0) from h4]
  rw [positive_def, upper_def, lower_def]
  have h0 : P 0 = alpha r (s 1) (s 4) (s 5) := rfl
  have h1 : P 1 = alpha r (s 2) (s 4) (s 5) := rfl
  have h2 : P 2 = alpha r (s 3) (s 4) (s 5) := rfl
  rw [h0, h1, h2]
  ring

/-- For a fixed excluded index, the ten choices of the lower pair give the same
normalized Whipple function on their common convergence domain,
Rao–Lakshminarayanan (4.8)–(4.10). -/
theorem positive_eq_of_same_first (r : Fin 6 → ℂ) (hr : ∑ i, r i = 0)
    (p q : Equiv.Perm (Fin 6)) (hpq : p 0 = q 0)
    (hp : LowerParametersRegular (lower r p)) (hq : LowerParametersRegular (lower r q))
    (hep : 0 < (alpha r (p 1) (p 2) (p 3)).re)
    (heq : 0 < (alpha r (q 1) (q 2) (q 3)).re) : positive r p = positive r q := by
  set τ := p⁻¹ * q with hτ
  have hτ0 : τ 0 = 0 := by
    rw [hτ, Equiv.Perm.mul_apply, ← hpq, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 5), ∀ t, τ t.succ = (σ t).succ := by
    refine ⟨(Equiv.Perm.decomposeFin τ).2, fun t => ?_⟩
    have h := Equiv.Perm.decomposeFin.symm_apply_apply τ
    have h0 : (Equiv.Perm.decomposeFin τ).1 = 0 := by
      have hz := Equiv.Perm.decomposeFin_symm_apply_zero (Equiv.Perm.decomposeFin τ).1
        (Equiv.Perm.decomposeFin τ).2
      rw [Prod.mk.eta, h, hτ0] at hz
      exact hz.symm
    conv_lhs => rw [← h]
    rw [← Prod.mk.eta (p := Equiv.Perm.decomposeFin τ), Equiv.Perm.decomposeFin_symm_apply_succ,
      h0, Equiv.swap_self, Equiv.refl_apply]
  have hqp : ∀ t : Fin 5, q t.succ = p (σ t).succ := by
    intro t
    rw [← hσ t, hτ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have hx : (fun t : Fin 5 => r (q t.succ)) = (fun t : Fin 5 => r (p t.succ)) ∘ σ := by
    funext t
    simp only [Function.comp_apply, hqp]
  have hP := positive_eq_thomae r hr p
  have hQ := positive_eq_thomae r hr q
  obtain ⟨hp3, hp4⟩ := thomae_parameters_lower r hr p
  obtain ⟨hq3, hq4⟩ := thomae_parameters_lower r hr q
  have hpE := thomae_parameters_excess r hr p
  have hqE := thomae_parameters_excess r hr q
  simp only at hP hQ hpE hqE
  rw [hx] at hQ hq3 hq4 hqE
  rw [hP, hQ]
  refine ThomaeCoordinates.normalized_threeF2_perm _ σ ?_ ?_ ?_ ?_
  · rw [hp3, hp4]; exact hp
  · rw [hq3, hq4]; exact hq
  · rw [hpE]; exact hep
  · rw [hqE]; exact heq

/-- Six fixed arrangements choosing the terminating upper parameter in the two blocks,
Rao–Lakshminarayanan (4.36)–(4.56). -/
@[expose]
def arrangement : Fin 6 → Equiv.Perm (Fin 6) :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2,
    Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5,
    Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 2 5,
    Equiv.swap 0 5 * Equiv.swap 1 3 * Equiv.swap 2 4]

/-- The three Gamma factors used in each terminating Whipple relation,
Rao–Lakshminarayanan (4.36)–(4.56), RL-4.06. -/
@[expose]
def terminatingFactor (r : Fin 6 → ℂ) (l : Fin 6) : ℂ :=
  if l.val < 3 then
    ∏ j ∈ Icc (3 : Fin 6) 5, Gamma (1 / 2 + (r 0 + r 1 + r 2 - r l) + r j)
  else ∏ k : Fin 3, Gamma (1 / 2 + (r 0 + r 1 + r 2 - r k.castSucc.castSucc.castSucc) + r l)

/-- The six fixed arrangements used in RL-4.06. -/
theorem arrangement_def : arrangement =
    ![1, Equiv.swap 0 1, Equiv.swap 0 2,
      Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5,
      Equiv.swap 0 4 * Equiv.swap 1 3 * Equiv.swap 2 5,
      Equiv.swap 0 5 * Equiv.swap 1 3 * Equiv.swap 2 4] := rfl

/-- The explicit Gamma products in the six terminating relations, RL-4.06. -/
theorem terminatingFactor_def (r : Fin 6 → ℂ) (l : Fin 6) :
    terminatingFactor r l = if l.val < 3 then
      ∏ j ∈ Icc (3 : Fin 6) 5, Gamma (1 / 2 + (r 0 + r 1 + r 2 - r l) + r j)
    else ∏ k : Fin 3,
      Gamma (1 / 2 + (r 0 + r 1 + r 2 - r k.castSucc.castSucc.castSucc) + r l) := rfl

/-- The six normalized terminating Whipple functions agree with the prescribed sign,
Rao–Lakshminarayanan (4.36)–(4.56), RL-4.06. This states the regular Gamma-factor
locus; its exceptional finite extension is the denominator-cleared polynomial invariant. -/
theorem terminating_relations (N : ℕ) (r : Fin 6 → ℂ) (hr : ∑ i, r i = 0)
    (hN : alpha r 3 4 5 = -(N : ℂ))
    (hreg : ∀ l : Fin 6, LowerParametersRegular
      (lower (if l.val < 3 then r else -r) (arrangement l)))
    (hfac : ∀ l, terminatingFactor r l ≠ 0) (l : Fin 6) :
    terminatingFactor r 0 * positive r (arrangement 0) =
      terminatingFactor r l *
        (if l.val < 3 then positive r (arrangement l)
          else (-1 : ℂ) ^ N * negative r (arrangement l)) := by
  sorry

open DLMF.Hypergeometric.TransformationGroups

/-- The sign character in the signed-permutation realization, RL-4.10. -/
@[expose]
def epsilon (g : terminatingGroup) : ℂ := if g.val.2 = 1 then 1 else -1

/-- The signed action on Whipple coordinates, Rao–Lakshminarayanan (4.57)–(4.69). -/
@[expose]
def action (g : terminatingGroup) (r : Fin 6 → ℂ) (i : Fin 6) : ℂ :=
  epsilon g * r (g.val.1⁻¹ i)

/-- The five terminating parameters extracted from the six Whipple coordinates,
Rao–Lakshminarayanan (4.6)–(4.11). -/
@[expose]
def parameters (r : Fin 6 → ℂ) : Fin 5 → ℂ :=
  ![alpha r 1 4 5, alpha r 2 4 5, 1 + alpha r 3 4 5, beta r 4 0, beta r 5 0]

/-- The defining sign character, RL-4.10. -/
theorem epsilon_def (g : terminatingGroup) : epsilon g = if g.val.2 = 1 then 1 else -1 := rfl

/-- The defining signed coordinate action, RL-4.07. -/
theorem action_def (g : terminatingGroup) (r : Fin 6 → ℂ) (i : Fin 6) :
    action g r i = epsilon g * r (g.val.1⁻¹ i) := rfl

/-- The five original parameters from Whipple coordinates, RL-4.10. -/
theorem parameters_def (r : Fin 6 → ℂ) : parameters r =
    ![alpha r 1 4 5, alpha r 2 4 5, 1 + alpha r 3 4 5, beta r 4 0, beta r 5 0] := rfl

/-- The sign is multiplicative, Rao–Lakshminarayanan (4.93)–(4.95), RL-4.10. -/
theorem epsilon_mul (g h : terminatingGroup) : epsilon (g * h) = epsilon g * epsilon h := by
  have htwo (j : Multiplicative (ZMod 2)) : j = 1 ∨ j = Multiplicative.ofAdd 1 := by
    change Multiplicative.toAdd j = 0 ∨ Multiplicative.toAdd j = 1
    generalize Multiplicative.toAdd j = a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hsquare : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
  rcases htwo g.val.2 with hg | hg <;> rcases htwo h.val.2 with hh | hh
  all_goals
    simp only [epsilon, Subgroup.coe_mul, Prod.snd_mul, hg, hh, one_mul, mul_one]
    norm_num [← pow_two, hsquare]

/-- The terminating polynomial is symmetric in its two free upper parameters. -/
theorem scaledThreeF2_swap_upper (N : ℕ) (v : Fin 5 → ℂ) :
    TerminatingTransformations.scaledThreeF2 N v =
      TerminatingTransformations.scaledThreeF2 N ![v 1, v 0, v 2, v 3, v 4] := by
  simp only [TerminatingTransformations.scaledThreeF2]
  refine sum_congr rfl fun k _ => ?_
  simp only [Matrix.cons_val]
  ring

/-- The terminating polynomial is symmetric in its two lower parameters. -/
theorem scaledThreeF2_swap_lower (N : ℕ) (v : Fin 5 → ℂ) :
    TerminatingTransformations.scaledThreeF2 N v =
      TerminatingTransformations.scaledThreeF2 N ![v 0, v 1, v 2, v 4, v 3] := by
  simp only [TerminatingTransformations.scaledThreeF2]
  refine sum_congr rfl fun k _ => ?_
  simp only [Matrix.cons_val]
  ring

/-- The inverses of the three signed generators, as explicit face maps. -/
theorem terminatingGenerator_inv_apply : ∀ i : Fin 3, ∀ j : Fin 6,
    (terminatingGenerator i).1⁻¹ j = ![![5, 3, 4, 1, 2, 0], ![0, 2, 1, 3, 4, 5],
      ![0, 1, 2, 3, 5, 4]] i j := by
  decide

/-- The signs of the three generators: only the block exchange is odd. -/
theorem epsilon_terminatingGenerator (i : Fin 3) (h : terminatingGenerator i ∈ terminatingGroup) :
    epsilon ⟨terminatingGenerator i, h⟩ = ![-1, 1, 1] i := by
  fin_cases i <;> simp [epsilon, terminatingGenerator]

/-- Each signed generator multiplies the terminating polynomial by its sign to the power `N`:
the block exchange is the Weber–Erdélyi map, the other two permute parameters. -/
theorem scaledThreeF2_generator (N : ℕ) (r : Fin 6 → ℂ) (hr : ∑ i, r i = 0)
    (hN : alpha r 3 4 5 = -(N : ℂ)) (i : Fin 3)
    (h : terminatingGenerator i ∈ terminatingGroup) :
    TerminatingTransformations.scaledThreeF2 N (parameters r) =
      epsilon ⟨_, h⟩ ^ N *
        TerminatingTransformations.scaledThreeF2 N (parameters (action ⟨_, h⟩ r)) := by
  have h5 : r 5 = -(r 0 + r 1 + r 2 + r 3 + r 4) := by
    rw [Fin.sum_univ_six] at hr; linear_combination hr
  rw [epsilon_terminatingGenerator]
  fin_cases i
  · have hv : parameters (action ⟨_, h⟩ r) =
        TerminatingTransformations.weberMap (parameters r) := by
      funext j
      fin_cases j <;> simp [parameters, TerminatingTransformations.weberMap, alpha, beta, action,
        epsilon_terminatingGenerator, terminatingGenerator_inv_apply, h5] <;> ring
    have ht : parameters r 2 = 1 - N := by
      rw [show parameters r 2 = 1 + alpha r 3 4 5 from rfl, hN]; ring
    rw [hv]
    exact TerminatingTransformations.scaledThreeF2_weber N _ ht
  · have hv : parameters (action ⟨_, h⟩ r) =
        ![parameters r 1, parameters r 0, parameters r 2, parameters r 3, parameters r 4] := by
      funext j
      fin_cases j <;> simp [parameters, alpha, beta, action,
        epsilon_terminatingGenerator, terminatingGenerator_inv_apply]
    rw [hv]
    simp only [Fin.mk_one, Matrix.cons_val, one_pow, one_mul]
    exact scaledThreeF2_swap_upper N (parameters r)
  · have hv : parameters (action ⟨_, h⟩ r) =
        ![parameters r 0, parameters r 1, parameters r 2, parameters r 4, parameters r 3] := by
      funext j
      fin_cases j <;> simp [parameters, alpha, beta, action,
        epsilon_terminatingGenerator, terminatingGenerator_inv_apply] <;> ring
    rw [hv]
    simp only [Fin.reduceFinMk, Matrix.cons_val, one_pow, one_mul]
    exact scaledThreeF2_swap_lower N (parameters r)

/-- The signed action composes: acting by `g * h` is acting by `h` and then by `g`. -/
theorem action_mul (g h : terminatingGroup) (r : Fin 6 → ℂ) :
    action (g * h) r = action g (action h r) := by
  funext i
  simp only [action, epsilon_mul, Subgroup.coe_mul, Prod.fst_mul, mul_inv_rev,
    Equiv.Perm.coe_mul, Function.comp_apply]
  ring

/-- The identity acts trivially. -/
theorem action_one (r : Fin 6 → ℂ) : action 1 r = r := by
  funext i
  simp [action, epsilon]

/-- The sign of the identity is one. -/
theorem epsilon_one : epsilon 1 = 1 := by
  simp [epsilon]

/-- Each signed generator preserves the terminating coordinate on zero-sum coordinates. -/
theorem alpha_action_terminatingGenerator (i : Fin 3)
    (h : terminatingGenerator i ∈ terminatingGroup) (r : Fin 6 → ℂ) (hr : ∑ i, r i = 0) :
    alpha (action ⟨_, h⟩ r) 3 4 5 = alpha r 3 4 5 := by
  have h5 : r 5 = -(r 0 + r 1 + r 2 + r 3 + r 4) := by
    rw [Fin.sum_univ_six] at hr; linear_combination hr
  fin_cases i <;> simp [alpha, action, epsilon_terminatingGenerator,
    terminatingGenerator_inv_apply, h5] <;> ring

/-- The signed action preserves the zero-sum condition. -/
theorem sum_action (g : terminatingGroup) (r : Fin 6 → ℂ) (hr : ∑ i, r i = 0) :
    ∑ i, action g r i = 0 := by
  simp only [action, ← mul_sum]
  rw [Equiv.sum_comp (g.val.1⁻¹) r, hr, mul_zero]

/-- The signed action preserves the terminating coordinate `alpha r 3 4 5` on zero-sum
coordinates. -/
theorem alpha_action (g : terminatingGroup) (r : Fin 6 → ℂ) (hr : ∑ i, r i = 0) :
    alpha (action g r) 3 4 5 = alpha r 3 4 5 := by
  obtain ⟨g, hg⟩ := g
  induction hg using Subgroup.closure_induction_left generalizing r with
  | one => exact congrArg (alpha · 3 4 5) (action_one r)
  | mul_left x hx y hy ih =>
    obtain ⟨i, rfl⟩ := hx
    have hgen : terminatingGenerator i ∈ terminatingGroup := Subgroup.subset_closure ⟨i, rfl⟩
    rw [show (⟨_, mul_mem hgen hy⟩ : terminatingGroup) = ⟨_, hgen⟩ * ⟨y, hy⟩ from rfl,
      action_mul, alpha_action_terminatingGenerator i hgen _ (sum_action _ r hr), ih r hr]
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨i, rfl⟩ := hx
    have hgen : terminatingGenerator i ∈ terminatingGroup := Subgroup.subset_closure ⟨i, rfl⟩
    have h := terminatingGenerator_sq i
    rw [pow_two] at h
    simp only [inv_eq_of_mul_eq_one_right h]
    rw [show (⟨_, mul_mem hgen hy⟩ : terminatingGroup) = ⟨_, hgen⟩ * ⟨y, hy⟩ from rfl,
      action_mul, alpha_action_terminatingGenerator i hgen _ (sum_action _ r hr), ih r hr]

/-- Polynomial invariance under every generated terminating transformation,
Rao–Lakshminarayanan (4.93)–(4.95). -/
theorem scaledThreeF2_action (N : ℕ) (r : Fin 6 → ℂ) (hr : ∑ i, r i = 0)
    (hN : alpha r 3 4 5 = -(N : ℂ)) (g : terminatingGroup) :
    TerminatingTransformations.scaledThreeF2 N (parameters r) =
      epsilon g ^ N * TerminatingTransformations.scaledThreeF2 N (parameters (action g r)) := by
  obtain ⟨g, hg⟩ := g
  have key : ∀ (i : Fin 3) (y) (hy : y ∈ terminatingGroup) (r : Fin 6 → ℂ), ∑ i, r i = 0 →
      alpha r 3 4 5 = -(N : ℂ) →
      (TerminatingTransformations.scaledThreeF2 N (parameters r) =
        epsilon ⟨y, hy⟩ ^ N *
          TerminatingTransformations.scaledThreeF2 N (parameters (action ⟨y, hy⟩ r))) →
      TerminatingTransformations.scaledThreeF2 N (parameters r) =
        epsilon ⟨terminatingGenerator i * y, mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) hy⟩ ^ N *
          TerminatingTransformations.scaledThreeF2 N (parameters (action
            ⟨terminatingGenerator i * y, mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) hy⟩ r)) := by
    intro i y hy r hr hN ih
    have hgen : terminatingGenerator i ∈ terminatingGroup := Subgroup.subset_closure ⟨i, rfl⟩
    have e : (⟨terminatingGenerator i * y, mul_mem hgen hy⟩ : terminatingGroup) =
      ⟨_, hgen⟩ * ⟨y, hy⟩ := rfl
    rw [e, action_mul, epsilon_mul, mul_pow, ih,
      scaledThreeF2_generator N _ (sum_action _ r hr) ((alpha_action _ r hr).trans hN) i hgen]
    ring
  induction hg using Subgroup.closure_induction_left generalizing r with
  | one =>
    rw [show (⟨1, one_mem _⟩ : terminatingGroup) = 1 from rfl, action_one, epsilon_one,
      one_pow, one_mul]
  | mul_left x hx y hy ih =>
    obtain ⟨i, rfl⟩ := hx
    exact key i y hy r hr hN (ih r hr hN)
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨i, rfl⟩ := hx
    have h := terminatingGenerator_sq i
    rw [pow_two] at h
    simp only [inv_eq_of_mul_eq_one_right h]
    exact key i y hy r hr hN (ih r hr hN)

/-- The signed action as a linear representation. -/
@[expose]
def actionRepresentation : Representation ℂ terminatingGroup (Fin 6 → ℂ) where
  toFun g :=
    { toFun := action g
      map_add' := fun v w => by funext i; simp [action, mul_add]
      map_smul' := fun c v => by funext i; simp [action]; ring }
  map_one' := LinearMap.ext action_one
  map_mul' g h := LinearMap.ext (action_mul g h)

/-- The representation acts by the signed coordinate action. -/
theorem actionRepresentation_apply (g : terminatingGroup) (v : Fin 6 → ℂ) :
    actionRepresentation g v = action g v := rfl

/-- The block sign vector, `1` on the first triple and `-1` on the second. -/
@[expose]
def blockSign (i : Fin 6) : ℂ := if i.val < 3 then 1 else -1

/-- The sign squares to one. -/
theorem epsilon_sq (g : terminatingGroup) : epsilon g * epsilon g = 1 := by
  unfold epsilon; split_ifs <;> norm_num

/-- Every element maps blocks to blocks, exchanging them exactly when its sign is `-1`. -/
theorem blockSign_inv_apply (g : terminatingGroup) (i : Fin 6) :
    blockSign (g.val.1⁻¹ i) = epsilon g * blockSign i := by
  obtain ⟨g, hg⟩ := g
  have key : ∀ (k : Fin 3) (y) (hy : y ∈ terminatingGroup),
      (∀ i, blockSign ((⟨y, hy⟩ : terminatingGroup).val.1⁻¹ i) =
        epsilon ⟨y, hy⟩ * blockSign i) →
      ∀ i, blockSign ((⟨terminatingGenerator k * y,
          mul_mem (Subgroup.subset_closure ⟨k, rfl⟩) hy⟩ : terminatingGroup).val.1⁻¹ i) =
        epsilon ⟨terminatingGenerator k * y, mul_mem (Subgroup.subset_closure ⟨k, rfl⟩) hy⟩ *
          blockSign i := by
    intro k y hy ih i
    have hgen : terminatingGenerator k ∈ terminatingGroup := Subgroup.subset_closure ⟨k, rfl⟩
    rw [show (⟨_, mul_mem hgen hy⟩ : terminatingGroup) = ⟨_, hgen⟩ * ⟨y, hy⟩ from rfl,
      epsilon_mul]
    have hk : blockSign ((terminatingGenerator k).1⁻¹ i) =
        epsilon ⟨_, hgen⟩ * blockSign i := by
      rw [epsilon_terminatingGenerator]
      fin_cases k <;> fin_cases i <;> simp [blockSign, terminatingGenerator_inv_apply]
    calc blockSign ((⟨_, hgen⟩ * ⟨y, hy⟩ : terminatingGroup).val.1⁻¹ i)
        = blockSign ((⟨y, hy⟩ : terminatingGroup).val.1⁻¹ ((terminatingGenerator k).1⁻¹ i)) :=
          rfl
      _ = _ := by rw [ih, hk]; ring
  induction hg using Subgroup.closure_induction_left generalizing i with
  | one => simp [epsilon]
  | mul_left x hx y hy ih =>
    obtain ⟨k, rfl⟩ := hx
    exact key k y hy ih i
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨k, rfl⟩ := hx
    have h := terminatingGenerator_sq k
    rw [pow_two] at h
    simp only [inv_eq_of_mul_eq_one_right h]
    exact key k y hy ih i

/-- The two block sums of a coordinate vector. -/
@[expose]
def blockSumMap : (Fin 6 → ℂ) →ₗ[ℂ] ℂ × ℂ where
  toFun v := (v 0 + v 1 + v 2, v 3 + v 4 + v 5)
  map_add' v w := Prod.ext (by simp only [Pi.add_apply, Prod.fst_add]; ring)
    (by simp only [Pi.add_apply, Prod.snd_add]; ring)
  map_smul' c v := Prod.ext
    (by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst]; ring)
    (by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_snd]; ring)

/-- The vectors whose sums on both coordinate triples vanish. -/
@[expose]
def blockZeroSum : Submodule ℂ (Fin 6 → ℂ) := LinearMap.ker blockSumMap

/-- Membership in `blockZeroSum`: both block sums vanish. -/
theorem mem_blockZeroSum (v : Fin 6 → ℂ) :
    v ∈ blockZeroSum ↔ v 0 + v 1 + v 2 = 0 ∧ v 3 + v 4 + v 5 = 0 := by
  simp [blockZeroSum, blockSumMap]

/-- The block zero-sum space has dimension four. -/
theorem finrank_blockZeroSum : Module.finrank ℂ blockZeroSum = 4 := by
  have hs : Function.Surjective blockSumMap := fun ⟨a, b⟩ =>
    ⟨![a, 0, 0, b, 0, 0], by simp [blockSumMap]⟩
  have h := LinearMap.finrank_range_add_finrank_ker blockSumMap
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fin_fun] at h
  change Module.finrank ℂ (LinearMap.ker blockSumMap) = 4
  omega

/-- The signed action preserves the block zero-sum space. -/
theorem action_mem_blockZeroSum (g : terminatingGroup) {v : Fin 6 → ℂ}
    (hv : v ∈ blockZeroSum) : action g v ∈ blockZeroSum := by
  rw [mem_blockZeroSum] at hv ⊢
  have hsum : ∑ i, action g v i = 0 := by
    rw [Fintype.sum_equiv (g.val.1⁻¹) (action g v) (fun j => epsilon g * v j)
      (fun j => rfl)]
    rw [← mul_sum, Fin.sum_univ_six]
    linear_combination epsilon g * (hv.1 + hv.2)
  have hsgn : ∑ i, blockSign i * action g v i = 0 := by
    rw [Fintype.sum_equiv (g.val.1⁻¹) _ (fun j => blockSign j * v j) (fun j => by
      simp only [action, blockSign_inv_apply]; ring)]
    simp only [Fin.sum_univ_six, blockSign]
    norm_num
    linear_combination hv.1 - hv.2
  simp only [Fin.sum_univ_six, blockSign] at hsum hsgn
  norm_num at hsgn
  constructor
  · linear_combination (hsum + hsgn) / 2
  · linear_combination (hsum - hsgn) / 2

/-- The transposition of the first and third coordinates, an element of the group. -/
theorem swap02_mem : ((Equiv.swap 0 2 : Equiv.Perm (Fin 6)), (1 : Multiplicative (ZMod 2))) ∈
    terminatingGroup := by
  have h : ((Equiv.swap 0 2 : Equiv.Perm (Fin 6)), (1 : Multiplicative (ZMod 2))) =
      terminatingGenerator 0 * terminatingGenerator 2 * terminatingGenerator 0 := by
    decide +kernel
  rw [h]
  exact mul_mem (mul_mem (Subgroup.subset_closure ⟨0, rfl⟩) (Subgroup.subset_closure ⟨2, rfl⟩))
    (Subgroup.subset_closure ⟨0, rfl⟩)

/-- The transposition of the first two coordinates, an element of the group. -/
theorem swap01_mem : ((Equiv.swap 0 1 : Equiv.Perm (Fin 6)), (1 : Multiplicative (ZMod 2))) ∈
    terminatingGroup := by
  have h : ((Equiv.swap 0 1 : Equiv.Perm (Fin 6)), (1 : Multiplicative (ZMod 2))) =
      (Equiv.swap 0 2, 1) * terminatingGenerator 1 * (Equiv.swap 0 2, 1) := by
    decide +kernel
  rw [h]
  exact mul_mem (mul_mem swap02_mem (Subgroup.subset_closure ⟨1, rfl⟩)) swap02_mem

/-- An unsigned transposition acts by permuting coordinates. -/
theorem action_swap {a b : Fin 6} (h : ((Equiv.swap a b : Equiv.Perm (Fin 6)),
    (1 : Multiplicative (ZMod 2))) ∈ terminatingGroup) (v : Fin 6 → ℂ) :
    action ⟨_, h⟩ v = v ∘ Equiv.swap a b := by
  funext i
  simp [action, epsilon]

/-- An invariant subspace containing `e₀ - e₁` contains the whole block zero-sum space. -/
theorem blockZeroSum_le_of_mem (W : Submodule ℂ (Fin 6 → ℂ))
    (hW : ∀ g v, v ∈ W → action g v ∈ W) (h01 : ![1, -1, 0, 0, 0, 0] ∈ W) :
    blockZeroSum ≤ W := by
  have hg0 : terminatingGenerator 0 ∈ terminatingGroup := Subgroup.subset_closure ⟨0, rfl⟩
  have h12 : ![0, 1, -1, 0, 0, 0] ∈ W := by
    have h := W.neg_mem (hW ⟨_, swap02_mem⟩ _ h01)
    rw [action_swap] at h
    convert h using 1
    funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have h35 : ![0, 0, 0, 1, 0, -1] ∈ W := by
    have h := hW ⟨_, hg0⟩ _ h01
    convert h using 1
    funext i; fin_cases i <;> simp [action, epsilon_terminatingGenerator,
      terminatingGenerator_inv_apply]
  have h34 : ![0, 0, 0, 1, -1, 0] ∈ W := by
    have h := W.neg_mem (hW ⟨_, hg0⟩ _ h12)
    convert h using 1
    funext i; fin_cases i <;> simp [action, epsilon_terminatingGenerator,
      terminatingGenerator_inv_apply]
  intro v hv
  rw [mem_blockZeroSum] at hv
  have e : v = v 0 • ![1, -1, 0, 0, 0, 0] + (v 0 + v 1) • ![0, 1, -1, 0, 0, 0] +
      (-v 5) • ![0, 0, 0, 1, 0, -1] + (-v 4) • ![0, 0, 0, 1, -1, 0] := by
    funext i; fin_cases i <;> simp
    · linear_combination hv.1
    · linear_combination hv.2
  rw [e]
  exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ h01) (W.smul_mem _ h12))
    (W.smul_mem _ h35)) (W.smul_mem _ h34)

/-- An invariant subspace containing a vector that is not constant on the first triple
contains `e₀ - e₁`. -/
theorem mem_of_ne_of_invariant (W : Submodule ℂ (Fin 6 → ℂ))
    (hW : ∀ g v, v ∈ W → action g v ∈ W) {u : Fin 6 → ℂ} (hu : u ∈ W)
    (h : u 0 ≠ u 1 ∨ u 1 ≠ u 2) : ![1, -1, 0, 0, 0, 0] ∈ W := by
  rcases h with h | h
  · have hd : u - action ⟨_, swap01_mem⟩ u = (u 0 - u 1) • ![1, -1, 0, 0, 0, 0] := by
      rw [action_swap]
      funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
    have hm := W.smul_mem (u 0 - u 1)⁻¹ (W.sub_mem hu (hW ⟨_, swap01_mem⟩ _ hu))
    rwa [hd, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h), one_smul] at hm
  · have h12 : ((Equiv.swap 1 2 : Equiv.Perm (Fin 6)), (1 : Multiplicative (ZMod 2))) ∈
        terminatingGroup := Subgroup.subset_closure ⟨1, rfl⟩
    have hd : u - action ⟨_, h12⟩ u = (u 1 - u 2) • ![0, 1, -1, 0, 0, 0] := by
      rw [action_swap]
      funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
    have hm := W.smul_mem (u 1 - u 2)⁻¹ (W.sub_mem hu (hW ⟨_, h12⟩ _ hu))
    rw [hd, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h), one_smul] at hm
    have hn := W.neg_mem (hW ⟨_, swap02_mem⟩ _ hm)
    rw [action_swap] at hn
    convert hn using 1
    funext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]

/-- The block zero-sum space is irreducible under the signed action. -/
theorem eq_bot_or_eq_blockZeroSum (W : Submodule ℂ (Fin 6 → ℂ)) (hle : W ≤ blockZeroSum)
    (hW : ∀ g v, v ∈ W → action g v ∈ W) : W = ⊥ ∨ W = blockZeroSum := by
  by_cases hW0 : W = ⊥
  · exact Or.inl hW0
  right
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  have hwV := (mem_blockZeroSum w).mp (hle hwW)
  refine le_antisymm hle (blockZeroSum_le_of_mem W hW ?_)
  by_cases h : w 0 ≠ w 1 ∨ w 1 ≠ w 2
  · exact mem_of_ne_of_invariant W hW hwW h
  have hg0 : terminatingGenerator 0 ∈ terminatingGroup := Subgroup.subset_closure ⟨0, rfl⟩
  refine mem_of_ne_of_invariant W hW (hW ⟨_, hg0⟩ _ hwW) ?_
  simp only [action, epsilon_terminatingGenerator, terminatingGenerator_inv_apply]
  simp only [not_or, not_not] at h
  by_contra h'
  simp only [Matrix.cons_val, not_or, not_not, neg_one_mul, neg_inj] at h'
  apply hw0
  funext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply]
  · linear_combination (hwV.1 + 2 * h.1 + h.2) / 3
  · linear_combination (hwV.1 - h.1 + h.2) / 3
  · linear_combination (hwV.1 - h.1 - 2 * h.2) / 3
  · linear_combination (hwV.2 + h'.2 - h'.1) / 3
  · linear_combination (hwV.2 - 2 * h'.2 - h'.1) / 3
  · linear_combination (hwV.2 + 2 * h'.1 + h'.2) / 3

/-- The signed action is faithful. -/
theorem actionRepresentation_injective : Function.Injective actionRepresentation := by
  intro g h hgh
  have hv : ∀ v, action g v = action h v := fun v => DFunLike.congr_fun hgh v
  have he : epsilon g = epsilon h := by
    simpa [action] using congrFun (hv fun _ => 1) 0
  have hne : epsilon h ≠ 0 := fun h0 => by simpa [h0] using epsilon_sq h
  have hp : ∀ j, g.val.1 j = h.val.1 j := by
    intro j
    have hj := congrFun (hv fun k => if k = j then 1 else 0) (g.val.1 j)
    have hinv : g.val.1⁻¹ (g.val.1 j) = j := g.val.1.symm_apply_apply j
    simp only [action, hinv, ite_true, mul_one, he] at hj
    by_contra hc
    have : h.val.1⁻¹ (g.val.1 j) ≠ j := fun e => hc (by
      have he' := congrArg h.val.1 e
      rwa [show h.val.1 (h.val.1⁻¹ (g.val.1 j)) = g.val.1 j from
        h.val.1.apply_symm_apply _] at he')
    simp only [this, ite_false, mul_zero, hne] at hj
  have htwo (j : Multiplicative (ZMod 2)) : j = 1 ∨ j = Multiplicative.ofAdd 1 := by
    change Multiplicative.toAdd j = 0 ∨ Multiplicative.toAdd j = 1
    generalize Multiplicative.toAdd j = a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hs : g.val.2 = h.val.2 := by
    have hne' : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    rcases htwo g.val.2 with hg | hg <;> rcases htwo h.val.2 with hh | hh <;>
      simp only [epsilon, hg, hh, hne', ite_true, ite_false] at he <;> first
      | exact hg.trans hh.symm | norm_num at he
  exact Subtype.ext (Prod.ext (Equiv.ext hp) hs)

/-- Every coordinate vector splits uniquely into a constant vector, a multiple of the block
sign vector and a vector of `blockZeroSum`. -/
theorem existsUnique_blockDecomposition (v : Fin 6 → ℂ) :
    ∃! p : ℂ × ℂ × blockZeroSum,
      v = fun i => p.1 + p.2.1 * (if i.val < 3 then 1 else -1) + p.2.2.val i := by
  set A := v 0 + v 1 + v 2
  set B := v 3 + v 4 + v 5
  let w : Fin 6 → ℂ := fun i => v i - (A + B) / 6 - (A - B) / 6 * (if i.val < 3 then 1 else -1)
  have hw : w ∈ blockZeroSum := by
    rw [mem_blockZeroSum]
    simp only [w, A, B]
    norm_num
    constructor <;> ring
  refine ⟨((A + B) / 6, (A - B) / 6, ⟨w, hw⟩), ?_, ?_⟩
  · funext i
    simp only [w]
    ring
  · rintro ⟨c, d, ⟨u, hu⟩⟩ hv
    rw [mem_blockZeroSum] at hu
    have h := fun i => congrFun hv i
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have h3 := h 3; have h4 := h 4; have h5 := h 5
    norm_num at h0 h1 h2 h3 h4 h5
    have hc : c = (A + B) / 6 := by
      simp only [A, B]; linear_combination (-h0 - h1 - h2 - h3 - h4 - h5 - hu.1 - hu.2) / 6
    have hd : d = (A - B) / 6 := by
      simp only [A, B]; linear_combination (-h0 - h1 - h2 + h3 + h4 + h5 - hu.1 + hu.2) / 6
    subst hc hd
    refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
    funext i
    have hi := h i
    simp only [w] at hi ⊢
    linear_combination -hi

/-- The signed coordinate action has the claimed faithful irreducible four-dimensional
summand and two one-dimensional summands, Rao–Lakshminarayanan (4.57)–(4.69), RL-4.07.
The four-dimensional summand consists of vectors whose sums on both triples vanish. -/
theorem exists_representation_decomposition :
    ∃ ρ : Representation ℂ terminatingGroup (Fin 6 → ℂ),
      (∀ g v i, ρ g v i = action g v i) ∧
      Function.Injective ρ ∧
      ∃ V : Submodule ℂ (Fin 6 → ℂ),
        (∀ v, v ∈ V ↔ v 0 + v 1 + v 2 = 0 ∧ v 3 + v 4 + v 5 = 0) ∧
        Module.finrank ℂ V = 4 ∧
        (∀ g v, v ∈ V → ρ g v ∈ V) ∧
        (∀ W : Submodule ℂ (Fin 6 → ℂ), W ≤ V →
          (∀ g v, v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = V) ∧
        (∀ g, ρ g (fun _ => 1) = fun _ => epsilon g) ∧
        (∀ g, ρ g (fun i => if i.val < 3 then 1 else -1) =
          fun i => if i.val < 3 then 1 else -1) ∧
        ∀ v : Fin 6 → ℂ, ∃! p : ℂ × ℂ × V,
          v = fun i => p.1 + p.2.1 * (if i.val < 3 then 1 else -1) + p.2.2.val i := by
  refine ⟨actionRepresentation, fun _ _ _ => rfl, actionRepresentation_injective,
    blockZeroSum, mem_blockZeroSum, finrank_blockZeroSum,
    fun g _ hv => action_mem_blockZeroSum g hv, fun W hle hW => eq_bot_or_eq_blockZeroSum W hle hW,
    fun g => ?_, fun g => ?_, existsUnique_blockDecomposition⟩
  · funext i
    simp [actionRepresentation_apply, action]
  · funext i
    have h := blockSign_inv_apply g i
    simp only [blockSign] at h
    simp only [actionRepresentation_apply, action, h, ← mul_assoc, epsilon_sq, one_mul]

end DLMF.Hypergeometric.WhippleCoordinates
