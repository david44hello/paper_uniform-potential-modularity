-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniformPotentialModularity.Core
import Mathlib.Tactic

public section

/-!
# Abstract Conditional-Implication Deductions — Theorems A–C, Corollary D, and Theorems E–G
-/

namespace UniformPotentialModularity

/-- **Theorem A (§1.1, §3 — Abstract Conditional Implication):** Splits `jInvOf E` in/out of the
finite set `excJ`, combining `[FLHS]` modularity with the constructed `hasSolvableClosureStep`
field `B` and `[NT]`/`[BLGGT]` symmetric-power upgrades, plus the iterative disjoint-closure
sequence. -/
theorem thm_A_uniform_potential_modularity (inp : ThmAInput) :
    inp.excJ.Finite ∧
    (∃ B : inp.Field,
      inp.isTotallyReal B ∧ inp.isFiniteOverF B ∧ inp.degGtOne B ∧
      inp.isLinearlyDisjointFromPT B ∧ inp.closureDisjointFromP B ∧ inp.closureNonsolvable B ∧
      inp.hasSolvableClosureStep B ∧
      (∀ E : inp.Curve, inp.isNonCM E →
        inp.modularOver E B ∧
        inp.strongAllSymPowersOver E B ∧
        inp.strongAllSymPowersOnClosureAndSolvableFixed E B)) ∧
    (∀ n : ℕ,
      inp.isTotallyReal (inp.closureChainStep n) ∧
      inp.closureDisjointFromP (inp.closureChainStep n) ∧
      inp.isLinearlyDisjointFromPT (inp.closureChainStep n) ∧
      inp.closureDisjointFromAllPrev n ∧
      ∀ k < n, inp.closureChainStep k ≠ inp.closureChainStep n) := by
  refine ⟨inp.excJ_finite, ?_, inp.closureChain_step_ok⟩
  rcases inp.blggt_frattini_field with
    ⟨B, hTR, hFin, hDeg, hDisj, hClosDisj, hNonsolv, hSolvStep, hExcMod⟩
  refine ⟨B, hTR, hFin, hDeg, hDisj, hClosDisj, hNonsolv, hSolvStep, fun E hNonCM => ?_⟩
  have hMod : inp.modularOver E B := by
    by_cases hj : inp.jInvOf E ∈ inp.excJ
    · exact hExcMod E hNonCM hj
    · exact inp.flhs_persistence_and_modularity B hTR hDisj E hNonCM (inp.flhs_dichotomy E hNonCM hj)
  rcases inp.nt_strong_sym_powers B hTR hSolvStep E hNonCM hMod with ⟨hSymB, hSymClos⟩
  exact ⟨hMod, hSymB, hSymClos⟩

/-- **Theorem B (§1.2, §6 — Abstract Conditional Implication):** Assembles composita height
`3 ≤ I.sup prescribedA`, mixed signature, closure/tower-obstruction clauses, all-curve isogeny
preservation from torsion disjointness, and non-CM interval + tower automorphy. -/
theorem thm_B_mixed_fields_prescribed_towers (inp : ThmBInput) :
    (∀ I : Finset ℕ, I.Nonempty →
      inp.isMixedOverEveryRealPlace (inp.compE I) ∧
      inp.isMinimalNormalClosure (inp.compL I) (inp.compE I) ∧
      inp.fittingHeightOverReal (inp.compL I) = I.sup inp.prescribedA ∧
      3 ≤ inp.fittingHeightOverReal (inp.compL I) ∧
      inp.galMapMatchesPrescribed I ∧
      inp.permCharOutsideTowerSpanOverB I ∧
      inp.permCharOutsideTowerSpanOverF I ∧
      ((∃ i ∈ I, 1 < inp.orderJ i) → inp.permCharOutsideTowerSpanOverX I)) ∧
    (inp.allLDisjointFromTF ∧
      ∀ E : inp.Curve,
        inp.noNewPrimeIsogeny E ∧ inp.existingIsogeniesRetained E) ∧
    (∀ I : Finset ℕ, I.Nonempty → ∀ R : inp.Field, inp.isSolvableRealOrCM R →
      inp.galMRoverESplits I R ∧
      ∀ Y : inp.Field, inp.inIntervalEMR Y I R →
        ∀ E : inp.Curve, inp.isNonCM E →
          inp.genuineCuspidalAllSymPowers E Y ∧
          ∀ T : inp.Field, inp.isTowerOver T Y → inp.genuineCuspidalAllSymPowers E T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hI
    rcases inp.composita_mixed_and_closure I hI with ⟨hMix, hClos, hGal⟩
    rcases inp.composita_tower_obstruction I hI with ⟨hObsB, hObsF, hObsX⟩
    have hH := inp.composita_height_max I hI
    rcases hI with ⟨i₀, hi₀⟩
    have hGe3 : 3 ≤ inp.fittingHeightOverReal (inp.compL I) := by
      rw [hH]
      exact le_trans (inp.prescribedA_ge3 i₀) (Finset.le_sup hi₀)
    exact ⟨hMix, hClos, hH, hGe3, hGal, hObsB, hObsF, hObsX⟩
  · exact ⟨inp.joint_torsion_disjoint,
      inp.torsion_disjoint_preserves_isogenies inp.joint_torsion_disjoint⟩
  · intro I hI R hR
    refine ⟨inp.interval_galois_product I hI R hR, fun Y hY E hE => ?_⟩
    have hAutY := inp.interval_strong_change I hI R hR Y hY E hE
    exact ⟨hAutY, fun T hT => inp.tower_persistence Y T hT E hE hAutY⟩

/-- **Theorem C (§1.2, §6.6 — Abstract Conditional Implication):** Original-base automorphy on
interval fields `Y` and every tower `T/Y` for modular non-CM elliptic curves (plus finite-list
isogeny preservation) and Hilbert forms branching on `J_i = 1` vs odd weight with
`[K(ζ_r) : K] > 2`. -/
theorem thm_C_original_base_elliptic_and_hilbert (inp : ThmCInput) :
    (∀ I : Finset ℕ, I.Nonempty → ∀ Y : inp.Field, inp.inInterval Y I →
      ∀ E : inp.EllCurve, inp.isModularNonCM E →
        inp.ellStrongSymPowers E Y ∧
        ∀ T : inp.Field, inp.isTowerOver T Y → inp.ellStrongSymPowers E T) ∧
    (∀ S : Finset inp.EllCurve, (∀ E ∈ S, inp.isModularNonCM E) →
      inp.preservesPrimeIsogenyLines S) ∧
    (∀ I : Finset ℕ, I.Nonempty → ∀ Y : inp.Field, inp.inInterval Y I →
      ∀ f : inp.HilbForm, inp.isRegularAlgNonCMHilb f →
        ((∀ i ∈ I, inp.orderJ i = 1) ∨
          (Odd (inp.detWeight f) ∧
            ∀ i ∈ I, ∀ r : ℕ, Nat.Prime r → r ∣ inp.orderJ i → 2 < inp.coeffDegOverCyclo f r)) →
        inp.hilbStrongSymPowers f Y ∧
        ∀ T : inp.Field, inp.isTowerOver T Y → inp.hilbStrongSymPowers f T) := by
  refine ⟨?_, fun S hS => inp.ell_finite_isogeny_preserve S hS, ?_⟩
  · intro I hI Y hY E hE
    have hEY := inp.ell_interval_change I hI Y hY E hE
    exact ⟨hEY, fun T hT => inp.ell_tower_persist Y T hT E hE hEY⟩
  · intro I hI Y hY f hf hcond
    have hfY : inp.hilbStrongSymPowers f Y := by
      rcases hcond with hJ1 | ⟨hOdd, hDeg⟩
      · exact inp.hilb_interval_change_trivialJ I hI hJ1 Y hY f hf
      · exact inp.hilb_interval_change_oddWeight I hI Y hY f hf hOdd hDeg
    exact ⟨hfY, fun T hT => inp.hilb_tower_persist Y T hT f hf hfY⟩

/-- **Corollary D (§1.3, §6.7 — Abstract Conditional Implication):** Packages Rankin–Selberg
products, independent pair entireness, Brauer finite twists, subnormal higher-rank twists, and
passage to the joint Sato–Tate product semicircle law. -/
theorem cor_D_rankin_selberg_and_joint_sato_tate (inp : CorDInput) :
    (∀ T : inp.Field, inp.isTowerField T → ∀ E : inp.Curve, inp.isNonCM E →
      inp.hasStrongSymPowers E T → ∀ m : ℕ, 1 ≤ m →
      (∀ Θ : inp.NativeCusp, ∀ ξ : inp.NativeLine,
        inp.hasCompletedRankinEqStrip E m Θ ξ T ∧
        (¬ inp.isTranslatedDual E m Θ ξ → inp.isEntireRankin E m Θ ξ T)) ∧
      (∀ ξ : inp.NativeLine, ∀ τ : inp.FiniteTwist,
        inp.finiteTwistMeromorphicEq E m ξ τ T ∧
        (inp.isPosMonomialSum τ → inp.finiteTwistEntire E m ξ τ T)) ∧
      (∀ Θ : inp.NativeCusp, ∀ τ : inp.FiniteTwist,
        inp.isSubnormalLineIndSum τ → inp.higherRankSubnormalTwistEq E m Θ τ T)) ∧
    (∀ T : inp.Field, inp.isTowerField T →
      ∀ E₁ E₂ : inp.Curve, inp.isNonCM E₁ → inp.isNonCM E₂ → inp.geomNonIsogenous E₁ E₂ →
      inp.hasStrongSymPowers E₁ T → inp.hasStrongSymPowers E₂ T →
      (∀ m₁ m₂ : ℕ, 0 < m₁ + m₂ → ∀ ξ : inp.NativeLine,
        inp.pairEntireExteriorUnit E₁ E₂ m₁ m₂ ξ T) ∧
      inp.jointSatoTateSemicircle E₁ E₂ T) := by
  refine ⟨?_, ?_⟩
  · intro T hT E hE hStr m hm
    exact ⟨fun Θ ξ => inp.rankin_completed T hT E hE hStr m hm Θ ξ,
           fun ξ τ => inp.brauer_finite_twist T hT E hE hStr m hm ξ τ,
           fun Θ τ hsub => inp.subnormal_higher_rank_twist T hT E hE hStr m hm Θ τ hsub⟩
  · intro T hT E₁ E₂ hE₁ hE₂ hNonIsog hStr₁ hStr₂
    have hpairs : ∀ m₁ m₂ : ℕ, 0 < m₁ + m₂ → ∀ ξ : inp.NativeLine,
        inp.pairEntireExteriorUnit E₁ E₂ m₁ m₂ ξ T :=
      fun m₁ m₂ hpos ξ => inp.independent_pair_entire T hT E₁ E₂ hE₁ hE₂ hNonIsog hStr₁ hStr₂ m₁ m₂ hpos ξ
    exact ⟨hpairs, inp.semicircle_law_from_vanishing_moments T hT E₁ E₂ hE₁ hE₂ hNonIsog hpairs⟩

/-- **Theorem E (§7.1–7.3 — Abstract Assumption Packaging):** Packages the infinite pairwise
nonisogenous non-CM sequence, cofinite no-isogeny over finite `B/F`, and cofinite strong interval
changes + no prime isogeny over `LR` for arbitrary totally real/CM Galois `R/F`. -/
theorem thm_E_infinite_independent_elliptic_family (inp : ThmEInput) :
    (∀ i : ℕ, inp.isNonCM (inp.seq i)) ∧
    (∀ i j : ℕ, i ≠ j → inp.allEmbeddingsNonIsog i j) ∧
    (∀ B : inp.Field, inp.isFiniteOverF B →
      ∃ N : ℕ, ∀ i ≥ N, ¬ inp.hasPrimeIsogenyOver (inp.seq i) B) ∧
    (∀ R : inp.Field, inp.isRealOrCMGalois R →
      ∃ N : ℕ, ∀ i ≥ N,
        inp.hasStrongIntervalChangesOverLR (inp.seq i) R ∧
        ¬ inp.hasPrimeIsogenyOverLR (inp.seq i) R) :=
  ⟨inp.seq_nonCM, inp.seq_pairwise_nonisog, inp.cofinite_no_isogeny, inp.nonsolvable_R_cofinite⟩

/-- **Theorem F (§7.4–7.5 — Abstract Conditional Implication):** Packages the sparse prime set
`P` (`Nat.Prime p ∧ 5 < p`, `p^{-ε}` summable) and combines both the tail Cartesian product `(7.6)`
and the separate all-large-prime `SL₂` action to exclude prime isogenies over `B ∏_{j ≠ i} D_j`. -/
theorem thm_F_division_fields_joint_independence (inp : ThmFInput) :
    (∀ p ∈ inp.exceptionalPrimes, Nat.Prime p ∧ 5 < p) ∧
    (∀ ε : ℝ, 0 < ε →
      Summable (fun p : inp.exceptionalPrimes => ((p : ℕ) : ℝ) ^ (-ε))) ∧
    (∀ B : inp.Field, inp.isFiniteOverF B →
      ∃ i₀ : ℕ,
        inp.tailContainsFullCartesianProduct i₀ B ∧
        inp.largePrimeSL2FixesSmallData i₀ B ∧
        ∀ i ≥ i₀, inp.noPrimeIsogenyOverOtherDivisions i B) := by
  refine ⟨inp.excPrimes_prime_gt5, inp.excPrimes_summable, fun B hB => ?_⟩
  rcases inp.tail_cartesian_image B hB with ⟨i₀, hCart, hLarge⟩
  exact ⟨i₀, hCart, hLarge, inp.cartesian_excludes_isogenies B i₀ hCart hLarge⟩

/-- **Theorem G (§8 — Abstract Conditional Implication):** Packages the injective family of fields
`Z` (`h ≥ 4`, primes `p_i > 3`, height `h - 1 ≥ 3`), interval automorphy, tower Rankin products,
and the §8.6 obstruction `admitsXCModel Y → containsZD Y Z` on interval fields `Y`. -/
theorem thm_G_cubic_mixed_layers_and_obstruction (inp : ThmGInput) :
    ∀ h : ℕ, 4 ≤ h → ∀ ps : List ℕ, (∀ p ∈ ps, Nat.Prime p ∧ 3 < p) →
      Function.Injective (inp.nonnormalZ h ps) ∧
      ∀ idx : ℕ,
        let Z := inp.nonnormalZ h ps idx
        inp.isTotallyImagNonCM Z ∧ inp.disjointFromR Z ∧
        inp.fittingHeightOverReal Z = h - 1 ∧ 3 ≤ inp.fittingHeightOverReal Z ∧
        inp.smallestTowerDeg3 Z ∧ inp.permCharOutsideTowerSpan Z ∧
        inp.galZDRoverZMatches Z ∧
        (∀ Y : inp.Field, inp.inIntervalZDR Y Z →
          (inp.admitsXCModel Y → inp.containsZD Y Z) ∧
          ∀ i : ℕ, inp.noPrimeIsogeny (inp.seq i) Y ∧
            inp.genuineCuspidalAllSymPowers (inp.seq i) Y ∧
            ∀ T : inp.Field, inp.isTowerOver T Y → inp.hasRankinOnTower (inp.seq i) T) := by
  intro h hh ps hps
  refine ⟨inp.nonnormalZ_inj h hh ps hps, fun idx => ?_⟩
  rcases inp.construct_Z h hh ps hps idx with ⟨hImag, hDisj, hHt, hDeg3, hObs, hGal⟩
  have hGe3 : 3 ≤ inp.fittingHeightOverReal (inp.nonnormalZ h ps idx) := by omega
  refine ⟨hImag, hDisj, hHt, hGe3, hDeg3, hObs, hGal, fun Y hY => ?_⟩
  refine ⟨fun hXC => inp.xc_requires_ZD (inp.nonnormalZ h ps idx) Y hY hXC, fun i => ?_⟩
  rcases inp.interval_automorphy h hh ps hps idx Y hY i with ⟨hNoIsog, hAut⟩
  exact ⟨hNoIsog, hAut, fun T hT => inp.tower_rankin Y T hT i hAut⟩

end UniformPotentialModularity
