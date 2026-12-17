-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniformPotentialModularity.Core
import Mathlib.Tactic

public section

/-!
# Structural Consistency Witnesses for Typed External Interfaces (Theorems A–N)

Concrete sample inhabitance proofs verifying logical non-vacuity of `ThmAInput` through `ThmNInput`
individually and jointly. Structural consistency checks only; global arithmetic and analytic
realizations remain external.
-/

namespace UniformPotentialModularity

private def sampleThmA : ThmAInput :=
  { Field := ℕ
    Curve := Unit
    JInv := Unit
    baseF := 0
    avoidP := 0
    isTotallyReal := fun _ => True
    isFiniteOverF := fun _ => True
    degGtOne := fun _ => True
    isLinearlyDisjointFromPT := fun _ => True
    closureDisjointFromP := fun _ => True
    closureNonsolvable := fun _ => True
    hasSolvableClosureStep := fun _ => True
    isNonCM := fun _ => True
    jInvOf := fun _ => ()
    excJ := ∅
    excJ_finite := Set.finite_empty
    passesFLHS357 := fun _ => True
    modularOver := fun _ _ => True
    strongAllSymPowersOver := fun _ _ => True
    strongAllSymPowersOnClosureAndSolvableFixed := fun _ _ => True
    flhs_dichotomy := fun _ _ _ => trivial
    blggt_frattini_field := ⟨1, trivial, trivial, trivial, trivial, trivial, trivial, trivial, fun _ _ _ => trivial⟩
    flhs_persistence_and_modularity := fun _ _ _ _ _ _ => trivial
    nt_strong_sym_powers := fun _ _ _ _ _ _ => ⟨trivial, trivial⟩
    closureChainStep := id
    closureDisjointFromAllPrev := fun _ => True
    closureChain_step_ok := fun _ => ⟨trivial, trivial, trivial, trivial, fun _ hkn => Nat.ne_of_lt hkn⟩ }

private def sampleThmB : ThmBInput :=
  { Field := Unit
    Curve := Unit
    FinGroup := Unit
    baseB := ()
    prescribedD := fun _ => ()
    prescribedJ := fun _ => ()
    prescribedA := fun _ => 3
    prescribedA_ge3 := fun _ => le_rfl
    orderJ := fun _ => 1
    orderJ_coprime6 := fun _ => Nat.coprime_one_left 6
    isNonCM := fun _ => True
    isSolvableRealOrCM := fun _ => True
    compE := fun _ => ()
    compL := fun _ => ()
    compM := fun _ => ()
    compX := fun _ => ()
    isMixedOverEveryRealPlace := fun _ => True
    isMinimalNormalClosure := fun _ _ => True
    fittingHeightOverReal := fun _ => 3
    galMapMatchesPrescribed := fun _ => True
    permCharOutsideTowerSpanOverB := fun _ => True
    permCharOutsideTowerSpanOverF := fun _ => True
    permCharOutsideTowerSpanOverX := fun _ => True
    allLDisjointFromTF := True
    noNewPrimeIsogeny := fun _ => True
    existingIsogeniesRetained := fun _ => True
    inIntervalEMR := fun _ _ _ => True
    isTowerOver := fun _ _ => True
    galMRoverESplits := fun _ _ => True
    genuineCuspidalAllSymPowers := fun _ _ => True
    single_position_height := fun _ => rfl
    composita_height_max := fun I hI => by
      symm
      exact le_antisymm (Finset.sup_le fun _ _ => le_rfl)
        (let ⟨i, hi⟩ := hI; Finset.le_sup (f := fun _ => (3 : ℕ)) hi)
    composita_mixed_and_closure := fun _ _ => ⟨trivial, trivial, trivial⟩
    composita_tower_obstruction := fun _ _ => ⟨trivial, trivial, fun _ => trivial⟩
    joint_torsion_disjoint := trivial
    torsion_disjoint_preserves_isogenies := fun _ _ => ⟨trivial, trivial⟩
    interval_galois_product := fun _ _ _ _ => trivial
    interval_strong_change := fun _ _ _ _ _ _ _ _ => trivial
    tower_persistence := fun _ _ _ _ _ _ => trivial }

private def sampleThmC : ThmCInput :=
  { Field := Unit
    EllCurve := Unit
    HilbForm := Unit
    baseF := ()
    fixedR := ()
    isModularNonCM := fun _ => True
    isRegularAlgNonCMHilb := fun _ => True
    detWeight := fun _ => 1
    coeffDegOverCyclo := fun _ _ => 3
    orderJ := fun _ => 1
    orderJ_coprime6 := fun _ => Nat.coprime_one_left 6
    inInterval := fun _ _ => True
    isTowerOver := fun _ _ => True
    ellStrongSymPowers := fun _ _ => True
    hilbStrongSymPowers := fun _ _ => True
    preservesPrimeIsogenyLines := fun _ => True
    ell_interval_change := fun _ _ _ _ _ _ => trivial
    ell_tower_persist := fun _ _ _ _ _ _ => trivial
    ell_finite_isogeny_preserve := fun _ _ => trivial
    hilb_interval_change_trivialJ := fun _ _ _ _ _ _ _ => trivial
    hilb_interval_change_oddWeight := fun _ _ _ _ _ _ _ _ => trivial
    hilb_tower_persist := fun _ _ _ _ _ _ => trivial }

private def sampleCorD : CorDInput :=
  { Field := Unit
    Curve := Unit
    NativeCusp := Unit
    NativeLine := Unit
    FiniteTwist := Unit
    isTowerField := fun _ => True
    isNonCM := fun _ => True
    geomNonIsogenous := fun _ _ => True
    hasStrongSymPowers := fun _ _ => True
    rankOf := fun _ => 1
    isTranslatedDual := fun _ _ _ _ => False
    hasCompletedRankinEqStrip := fun _ _ _ _ _ => True
    isEntireRankin := fun _ _ _ _ _ => True
    pairEntireExteriorUnit := fun _ _ _ _ _ _ => True
    isPosMonomialSum := fun _ => True
    isSubnormalLineIndSum := fun _ => True
    finiteTwistMeromorphicEq := fun _ _ _ _ _ => True
    finiteTwistEntire := fun _ _ _ _ _ => True
    higherRankSubnormalTwistEq := fun _ _ _ _ _ => True
    jointSatoTateSemicircle := fun _ _ _ => True
    rankin_completed := fun _ _ _ _ _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩
    independent_pair_entire := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
    brauer_finite_twist := fun _ _ _ _ _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩
    subnormal_higher_rank_twist := fun _ _ _ _ _ _ _ _ _ _ => trivial
    semicircle_law_from_vanishing_moments := fun _ _ _ _ _ _ _ _ => trivial }

private def sampleThmE : ThmEInput :=
  { Field := Unit
    Curve := Unit
    baseF := ()
    seq := fun _ => ()
    isNonCM := fun _ => True
    allEmbeddingsNonIsog := fun _ _ => True
    isFiniteOverF := fun _ => True
    isRealOrCMGalois := fun _ => True
    hasPrimeIsogenyOver := fun _ _ => False
    hasPrimeIsogenyOverLR := fun _ _ => False
    hasStrongIntervalChangesOverLR := fun _ _ => True
    seq_nonCM := fun _ => trivial
    seq_pairwise_nonisog := fun _ _ _ => trivial
    cofinite_no_isogeny := fun _ _ => ⟨0, fun _ _ h => h⟩
    nonsolvable_R_cofinite := fun _ _ => ⟨0, fun _ _ => ⟨trivial, fun h => h⟩⟩ }

private def sampleThmF : ThmFInput :=
  { Field := Unit
    Curve := Unit
    seq := fun _ => ()
    exceptionalPrimes := ∅
    isFiniteOverF := fun _ => True
    noPrimeIsogenyOverOtherDivisions := fun _ _ => True
    tailContainsFullCartesianProduct := fun _ _ => True
    largePrimeSL2FixesSmallData := fun _ _ => True
    excPrimes_prime_gt5 := fun _ hp => False.elim hp
    excPrimes_summable := fun _ _ => by
      have : Finite (∅ : Set ℕ) := Set.finite_empty.to_subtype
      exact Summable.of_finite
    tail_cartesian_image := fun _ _ => ⟨0, trivial, trivial⟩
    cartesian_excludes_isogenies := fun _ _ _ _ _ _ => trivial }

private def sampleThmG : ThmGInput :=
  { Field := ℕ × ℕ
    Curve := Unit
    baseF := (0, 0)
    prescribedR := (0, 0)
    seq := fun _ => ()
    nonnormalZ := fun h _ idx => (h - 1, idx)
    nonnormalZ_inj := fun _ _ _ _ _ _ h => congrArg Prod.snd h
    isTotallyImagNonCM := fun _ => True
    disjointFromR := fun _ => True
    fittingHeightOverReal := Prod.fst
    smallestTowerDeg3 := fun _ => True
    permCharOutsideTowerSpan := fun _ => True
    galZDRoverZMatches := fun _ => True
    inIntervalZDR := fun _ _ => True
    isTowerOver := fun _ _ => True
    noPrimeIsogeny := fun _ _ => True
    genuineCuspidalAllSymPowers := fun _ _ => True
    hasRankinOnTower := fun _ _ => True
    admitsXCModel := fun _ => True
    containsZD := fun _ _ => True
    construct_Z := fun _ _ _ _ _ => ⟨trivial, trivial, rfl, trivial, trivial, trivial⟩
    interval_automorphy := fun _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩
    tower_rankin := fun _ _ _ _ _ => trivial
    xc_requires_ZD := fun _ _ _ _ => trivial }

private noncomputable def sampleThmH : ThmHInput :=
  { Field := Unit
    NativeCusp := Unit
    baseX := ()
    isTowerOverX := fun _ => True
    hasOddComparison := True
    chosenVarianceExp := fun _ => 3 / 4
    chosenVarianceExp_bounds := fun _ _ => by constructor <;> norm_num
    meromorphicInHalfPlane := fun _ _ _ _ => True
    holomorphicUnitTimesCandidate := fun _ _ _ _ => True
    unitOnClosedRightHalfPlane := fun _ _ _ => True
    isTranslatedCandidateDual := fun _ _ _ => False
    holomorphicThroughoutHalfPlane := fun _ _ _ _ => True
    odd_comparison_valid := trivial
    cauchy_schwarz_halfplane := fun _ _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial, fun _ => ⟨trivial, trivial⟩⟩ }

private def sampleThmI : ThmIInput :=
  { Field := Unit
    baseX := ()
    oddM := ()
    secondQ := ()
    degM := 1
    degQ := 2
    degM_odd := ⟨0, rfl⟩
    degQ_not_dvd3 := by decide
    isTowerOverX := fun _ => True
    hasGenuineBinaryOnX := True
    hasOddCompUpTo := fun _ => True
    hasSecondCompAt := fun _ => True
    goodDegOneTensorTraceMatches := fun _ => True
    allGoodPlacesMatch := fun _ => True
    allExceptionalPlacesMatch := fun _ => True
    genuineStrongOnTower := fun _ _ => True
    binary_valid := trivial
    odd_comp_valid := fun _ _ => trivial
    second_comp_valid := fun _ _ => trivial
    cube_root_step := fun _ _ _ _ _ _ _ => trivial
    phase_upgrade := fun _ _ _ => trivial
    positive_form_upgrade := fun _ _ _ => trivial
    tower_upgrade := fun _ _ _ _ _ => trivial }

private def sampleThmJ : ThmJInput :=
  { Field := Unit
    TernaryCusp := Unit
    NativeLine := Unit
    FiniteChar := Unit
    isTowerOverX := fun _ => True
    satisfies10_1 := fun _ _ => True
    hasCyclicIsogenyAt := fun _ => True
    isogenyYieldsChar := fun _ _ _ _ _ => ⟨(), fun _ _ => trivial⟩
    isTranslatedDualM2 := fun _ _ _ => False
    hasSingleTernaryEq := fun _ _ _ _ => True
    unitOnBothExteriors := fun _ _ _ _ => True
    char_implies_ternary_eq := fun _ _ _ _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩ }

private def sampleThmK : ThmKInput :=
  { Field := Unit
    TernaryCusp := Unit
    NativeLine := Unit
    VirtualRep := fun _ _ => Unit
    isTowerOverX := fun _ => True
    dimOf := fun _ => 0
    galOrder := fun _ _ => 1
    galOrder_pos := fun _ _ => le_rfl
    trivMinusReg := fun _ _ => ()
    dim_trivMinusReg := fun _ _ => rfl
    hasCompletedEqAndUnits := fun _ _ _ _ _ _ => True
    dim_zero_eq := fun _ _ _ _ _ _ _ _ _ _ => trivial }

private def sampleThmL : ThmLInput :=
  { Field := Unit
    NativeLine := Unit
    FiniteTwistP := Unit
    VirtualCharG := Unit
    isTowerOverE := fun _ => True
    layerActionOK := True
    hasChar10_1 := True
    vanishesOnN0 := fun _ => True
    part1SingleAndBinaryEq := fun _ _ _ _ => True
    part2Sym2Eq := fun _ _ _ _ => True
    part3UncondSym2Eq := fun _ _ _ _ => True
    layer_cond_holds := trivial
    deduce_part1 := fun _ _ _ _ _ _ _ => trivial
    deduce_part2 := fun _ _ _ _ _ _ _ _ => trivial
    deduce_part3 := fun _ _ _ _ _ _ _ _ => trivial }

private def sampleThmM : ThmMInput :=
  { Field := Unit
    NativeLine := Unit
    FiniteTwist := Unit
    isTowerOverE := fun _ => True
    movingPrimeCond := True
    twoElemsTrivialOddChar := True
    threeElemsInKernelTrivialNon3 := True
    hasPairCompletedEq := fun _ _ _ _ _ => True
    jointSignedSatoTate := fun _ => True
    moving_holds := trivial
    two_holds := trivial
    three_holds := trivial
    deduce_pairs := fun _ _ _ _ _ _ _ _ _ _ => trivial
    deduce_sato_tate := fun _ _ _ => trivial }

private def sampleThmN : ThmNInput :=
  { Field := Unit
    TernaryCusp := Unit
    NativeLine := Unit
    OrdinaryTwist := Unit
    isTowerOverX := fun _ => True
    isCyclicCubicInduced := fun _ => True
    entireIcosahedralTernary := fun _ _ _ _ => True
    entireOrdinaryNoTheta := fun _ _ _ _ => True
    entireOrdinaryCyclicTernary := fun _ _ _ _ _ => True
    entireSameCurveProduct := fun _ _ _ _ _ => True
    high_deg_entire := fun _ _ _ _ _ _ => trivial
    low_deg_entire := fun _ _ _ _ _ _ _ => trivial
    ordinary_item1 := fun _ _ _ _ _ _ => trivial
    ordinary_item2 := fun _ _ _ _ _ _ _ _ => trivial
    ordinary_item3 := fun _ _ _ _ _ _ _ _ _ => trivial }

/-- Individual non-vacuity inhabitation witnesses for all 14 typed interfaces (`ThmAInput` through
`ThmNInput`). Structural consistency check only; arithmetic realizations remain external. -/
theorem nv_all_individual_inputs :
    Nonempty ThmAInput ∧ Nonempty ThmBInput ∧ Nonempty ThmCInput ∧ Nonempty CorDInput ∧
    Nonempty ThmEInput ∧ Nonempty ThmFInput ∧ Nonempty ThmGInput ∧ Nonempty ThmHInput ∧
    Nonempty ThmIInput ∧ Nonempty ThmJInput ∧ Nonempty ThmKInput ∧ Nonempty ThmLInput ∧
    Nonempty ThmMInput ∧ Nonempty ThmNInput :=
  ⟨⟨sampleThmA⟩, ⟨sampleThmB⟩, ⟨sampleThmC⟩, ⟨sampleCorD⟩,
   ⟨sampleThmE⟩, ⟨sampleThmF⟩, ⟨sampleThmG⟩, ⟨sampleThmH⟩,
   ⟨sampleThmI⟩, ⟨sampleThmJ⟩, ⟨sampleThmK⟩, ⟨sampleThmL⟩,
   ⟨sampleThmM⟩, ⟨sampleThmN⟩⟩

/-- Joint non-vacuity inhabitation witness for the combined 14-tuple of all typed interfaces. -/
theorem nv_joint_all_inputs :
    Nonempty (ThmAInput × ThmBInput × ThmCInput × CorDInput ×
      ThmEInput × ThmFInput × ThmGInput × ThmHInput ×
      ThmIInput × ThmJInput × ThmKInput × ThmLInput ×
      ThmMInput × ThmNInput) :=
  ⟨(sampleThmA, sampleThmB, sampleThmC, sampleCorD,
    sampleThmE, sampleThmF, sampleThmG, sampleThmH,
    sampleThmI, sampleThmJ, sampleThmK, sampleThmL,
    sampleThmM, sampleThmN)⟩

end UniformPotentialModularity
