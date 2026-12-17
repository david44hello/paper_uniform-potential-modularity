-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniformPotentialModularity.Core

import Mathlib.Tactic

public section

/-!
# Headline Conditional Implications — Theorems H through N (§§9–15)

Abstract conditional deductions assembling Theorems H, I, J, K, L, M, and N from their typed
external/paper interfaces in `UniformPotentialModularity.Core`.
-/

namespace UniformPotentialModularity

/-- **Theorem H (§9.1 — Abstract Conditional Implication):** Instantiates `b_m = (1 + a_m)/2` from
the chosen variance convergence exponent `a_m ∈ (1/2, 1)` to deduce `1/2 < b_m < 1` and uniform
half-plane continuation across every tower `T` and native cuspidal test `Θ`. -/
theorem thm_H_common_open_halfplane_all_ranks (inp : ThmHInput) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ b_m : ℝ, (1 / 2 : ℝ) < b_m ∧ b_m < 1 ∧
        ∀ T : inp.Field, inp.isTowerOverX T → ∀ Θ : inp.NativeCusp,
          inp.meromorphicInHalfPlane m Θ T b_m ∧
          inp.holomorphicUnitTimesCandidate m Θ T b_m ∧
          (¬ inp.isTranslatedCandidateDual m Θ T →
            inp.holomorphicThroughoutHalfPlane m Θ T b_m ∧
            inp.unitOnClosedRightHalfPlane m Θ T) := by
  intro m hm
  obtain ⟨ha_lo, ha_hi⟩ := inp.chosenVarianceExp_bounds m hm
  refine ⟨(1 + inp.chosenVarianceExp m) / 2, by linarith, by linarith, ?_⟩
  exact inp.cauchy_schwarz_halfplane inp.odd_comparison_valid m hm
    (inp.chosenVarianceExp m) ha_lo ha_hi rfl

/-- **Theorem I (§9.2 — Abstract Conditional Implication):** Chains odd + prime-to-3 good degree-1
tensor-trace agreement -> phase-lemma all-good upgrade -> positive-form exceptional-place upgrade
-> cyclic tower strong realization. -/
theorem thm_I_second_comparison_strong_descent (inp : ThmIInput) :
    ∀ m : ℕ, 1 ≤ m →
      inp.goodDegOneTensorTraceMatches m ∧
      inp.allGoodPlacesMatch m ∧
      inp.allExceptionalPlacesMatch m ∧
      ∀ T : inp.Field, inp.isTowerOverX T → inp.genuineStrongOnTower m T := by
  intro m hm
  have h1 : inp.goodDegOneTensorTraceMatches m :=
    inp.cube_root_step m hm inp.binary_valid (inp.odd_comp_valid m hm)
      (inp.second_comp_valid m hm) inp.degM_odd inp.degQ_not_dvd3
  have h2 : inp.allGoodPlacesMatch m := inp.phase_upgrade m hm h1
  have h3 : inp.allExceptionalPlacesMatch m := inp.positive_form_upgrade m hm h2
  exact ⟨h1, h2, h3, inp.tower_upgrade m hm h3⟩

/-- **Theorem J (§10 — Abstract Conditional Implication):** Deduces single ternary equations from a
character satisfying `(10.1)` or from a cyclic `ℓ`-isogeny at an inert prime `ℓ ≥ 5`. -/
theorem thm_J_single_ternary_equation_criterion (inp : ThmJInput) :
    (∀ m : ℕ, 1 ≤ m → ∀ ν : inp.FiniteChar, inp.satisfies10_1 m ν →
      ∀ T : inp.Field, inp.isTowerOverX T → ∀ Θ : inp.TernaryCusp, ∀ ξ : inp.NativeLine,
        inp.hasSingleTernaryEq m Θ ξ T ∧
        ((m = 2 → ¬ inp.isTranslatedDualM2 Θ ξ T) → inp.unitOnBothExteriors m Θ ξ T)) ∧
    (∀ ℓ : ℕ, Nat.Prime ℓ → 5 ≤ ℓ → ℓ % 3 = 2 → inp.hasCyclicIsogenyAt ℓ →
      ∀ m : ℕ, 1 ≤ m → ∀ T : inp.Field, inp.isTowerOverX T →
        ∀ Θ : inp.TernaryCusp, ∀ ξ : inp.NativeLine,
          inp.hasSingleTernaryEq m Θ ξ T ∧
          ((m = 2 → ¬ inp.isTranslatedDualM2 Θ ξ T) → inp.unitOnBothExteriors m Θ ξ T)) := by
  refine ⟨inp.char_implies_ternary_eq, ?_⟩
  intro ℓ hℓ h5 hmod hisog m hm T hT Θ ξ
  obtain ⟨ν, hν⟩ := inp.isogenyYieldsChar ℓ hℓ h5 hmod hisog
  exact inp.char_implies_ternary_eq m hm ν (hν m hm) T hT Θ ξ

/-- **Theorem K (§11 — Abstract Conditional Implication):** Applies the dimension-zero angular-tower
equation premise to all `f` with `dimOf f = 0` and specifically to `trivMinusReg n T`. -/
theorem thm_K_integral_equations_two_angular_towers (inp : ThmKInput) :
    ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ∀ T : inp.Field, inp.isTowerOverX T →
      ∀ Θ : inp.TernaryCusp, ∀ ξ : inp.NativeLine,
        (∀ f : inp.VirtualRep n T, inp.dimOf f = 0 →
          inp.hasCompletedEqAndUnits n m T Θ ξ f) ∧
        inp.hasCompletedEqAndUnits n m T Θ ξ (inp.trivMinusReg n T) := by
  intro n m hn hm T hT Θ ξ
  refine ⟨inp.dim_zero_eq n hn m hm T hT Θ ξ, ?_⟩
  exact inp.dim_zero_eq n hn m hm T hT Θ ξ (inp.trivMinusReg n T) (inp.dim_trivMinusReg n T)

/-- **Theorem L (§13.1–13.4, Parts 1–3 — Abstract Conditional Implication):** Packages the three
conclusions (Parts 1–3 only) under the elementary-layer `(2, 3)`-action hypothesis. -/
theorem thm_L_finite_twists_elementary_layers (inp : ThmLInput) :
    ∀ T : inp.Field, inp.isTowerOverE T → ∀ m : ℕ, 1 ≤ m → ∀ ξ : inp.NativeLine,
      (∀ τ : inp.FiniteTwistP, inp.part1SingleAndBinaryEq m ξ τ T) ∧
      (inp.hasChar10_1 → ∀ τ : inp.FiniteTwistP, inp.part2Sym2Eq m ξ τ T) ∧
      (∀ f : inp.VirtualCharG, inp.vanishesOnN0 f → inp.part3UncondSym2Eq m ξ f T) := by
  intro T hT m hm ξ
  exact ⟨inp.deduce_part1 inp.layer_cond_holds T hT m hm ξ,
    fun h10 => inp.deduce_part2 inp.layer_cond_holds h10 T hT m hm ξ,
    inp.deduce_part3 inp.layer_cond_holds T hT m hm ξ⟩

/-- **Theorem M (§13.5 — Abstract Conditional Implication):** Chains moving-prime and layer-action
hypotheses to all pair completed equations `(m + n > 0)` and joint signed Sato–Tate. -/
theorem thm_M_moving_abelian_three_extension (inp : ThmMInput) :
    ∀ T : inp.Field, inp.isTowerOverE T →
      (∀ m n : ℕ, 0 < m + n → ∀ τ : inp.FiniteTwist, ∀ ξ : inp.NativeLine,
        inp.hasPairCompletedEq m n τ ξ T) ∧
      inp.jointSignedSatoTate T := by
  intro T hT
  have hpairs := inp.deduce_pairs inp.moving_holds inp.two_holds inp.three_holds T hT
  exact ⟨hpairs, inp.deduce_sato_tate T hT hpairs⟩

/-- **Theorem N (§15.4–15.5 — Abstract Conditional Implication):** Unifies the `m ≥ 3` and
`m ∈ {1, 2}` regimes for fixed external binary icosahedral twist `S` across all `m ≥ 1`, plus
ordinary `A₅` variants 1–3 (`m ≠ k` in item 3). -/
theorem thm_N_binary_icosahedral_twist_every_degree (inp : ThmNInput) :
    ∀ T : inp.Field, inp.isTowerOverX T →
      (∀ m : ℕ, 1 ≤ m → ∀ Θ : inp.TernaryCusp, ∀ ξ : inp.NativeLine,
        inp.entireIcosahedralTernary m Θ ξ T) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ ξ : inp.NativeLine, ∀ τ : inp.OrdinaryTwist,
        inp.entireOrdinaryNoTheta m ξ τ T) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ Θ : inp.TernaryCusp, inp.isCyclicCubicInduced Θ →
        ∀ ξ : inp.NativeLine, ∀ τ : inp.OrdinaryTwist,
        inp.entireOrdinaryCyclicTernary m Θ ξ τ T) ∧
      (∀ m k : ℕ, 1 ≤ m → 1 ≤ k → m ≠ k → ∀ ξ : inp.NativeLine, ∀ τ : inp.OrdinaryTwist,
        inp.entireSameCurveProduct m k ξ τ T) := by
  intro T hT
  refine ⟨?_, inp.ordinary_item1 T hT, inp.ordinary_item2 T hT, inp.ordinary_item3 T hT⟩
  intro m hm Θ ξ
  by_cases hm3 : 3 ≤ m
  · exact inp.high_deg_entire T hT m hm3 Θ ξ
  · exact inp.low_deg_entire T hT m hm (by omega) Θ ξ

end UniformPotentialModularity
