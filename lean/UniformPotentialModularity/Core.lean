-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

public section

/-!
# Core Definitions and Typed Interfaces for Uniform Potential Modularity

Shared pure-Mathlib definitions and abstract typed assumption-packaging interfaces for
*Uniform potential modularity of elliptic curves and all symmetric powers over fields of mixed
signature*.

The 12 pure-Mathlib core engines are proved unconditionally from Mathlib. The 14 interfaces
(`ThmAInput` through `ThmNInput`) are abstract conditional-implication schemes packaging both
cited external literature results (`[FLHS]`, `[BLGGT]`, `[NT]`, `[AC]`, `[BCDT]`, `[Co]`, `[JS]`,
`[JPS]`, `[GS]`, `[Ki]`, `[KS]`, `[Ram]`, `[GJ]`, `[JL]`, `[CPS]`, `[La]`, `[Tu]`, `[Se72]`,
`[Fa]`, `[SeR]`, `[Ko]`, `[NSW]`, `[AT]`, `[PS]`, `[HLTT]`, `[Sch]`, `[Va]`) and unformalized
arithmetic-geometric or analytic steps of this paper.
-/

namespace UniformPotentialModularity

open scoped BigOperators

/-! ### 1. Pure-Mathlib Definitions for §§2–5 -/

/-- Path quadratic form `(1/2)(x₀² + xₙ² + ∑ᵢ (xᵢ + xᵢ₊₁)²)` from §2.6, Eq. (2.8). -/
@[expose] noncomputable def pathQuadForm {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((x 0) ^ 2 + (x (Fin.last n)) ^ 2 +
    ∑ i : Fin n, (x i.castSucc + x i.succ) ^ 2)

/-- Circle phase map `Φ(z) = z / conj(z)` from §2.5. -/
@[expose] noncomputable def circlePhase (z : ℂ) : ℂ := z / starRingEnd ℂ z

/-- Subnormal subgroup relation `H ◁◁ G` defined inductively via finite normal chains (§4.1). -/
inductive IsSubnormal {G : Type*} [Group G] : Subgroup G → Prop
  | top : IsSubnormal ⊤
  | normal_of {H K : Subgroup G} (hK : IsSubnormal K) (hHK : H ≤ K)
      (hnorm : (H.subgroupOf K).Normal) : IsSubnormal H

/-- Inductive Fitting height bound `h(G) ≤ k` via normal nilpotent subgroups (§1.2, §6). -/
inductive HasFittingHeightLe : ∀ {G : Type}, [Group G] → ℕ → Prop
  | zero {G : Type} [Group G] [Subsingleton G] : HasFittingHeightLe (G := G) 0
  | succ {G : Type} [Group G] {k : ℕ} (N : Subgroup G) [N.Normal] [Group.IsNilpotent N]
      (hq : HasFittingHeightLe (G := G ⧸ N) k) : HasFittingHeightLe (G := G) (k + 1)

/-- Exact Fitting height `h` (`h ≥ 1`): bounded by `h` and not by `h - 1`. -/
@[expose] def HasExactFittingHeight (G : Type) [Group G] (h : ℕ) : Prop :=
  1 ≤ h ∧ HasFittingHeightLe (G := G) h ∧ ¬ HasFittingHeightLe (G := G) (h - 1)

/-- Determinant-one Chebyshev symmetric-power recurrence `C₀ = 1`, `C₁ = u`,
`C_{j+2} = u C_{j+1} - C_j` (§2.1, §5.2, §6.7). -/
@[expose] def chebC {R : Type*} [CommRing R] (u : R) : ℕ → R
  | 0 => 1
  | 1 => u
  | n + 2 => u * chebC u (n + 1) - chebC u n

/-- Chebyshev symmetric-power polynomial `C_n(X) ∈ R[X]` (§5.2, §5.6). -/
@[expose] noncomputable def chebPoly {R : Type*} [CommRing R] : ℕ → Polynomial R
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * chebPoly (n + 1) - chebPoly n

/-- Uncorrected fourth-degree relation `Q_*(t)` from §5.4, Eq. (5.4). -/
@[expose] def quarticQStar {R : Type*} [CommRing R] (s V w t : R) : R :=
  let J := 1 + s - V
  (t ^ 2 - w ^ 2) * (t ^ 2 - 2 * (1 + s) * w ^ 2) +
    J * ((2 * w ^ 2 - 2) * t ^ 2 + 3 - 2 * w ^ 2 - w ^ 4)

/-- Full fourth-degree relation `Q(t)` from §5.4, Eq. (5.4). -/
@[expose] def quarticQ {R : Type*} [CommRing R] (s V c d w t : R) : R :=
  let J := 1 + s - V
  let K0 := 1 + s + 2 * V
  quarticQStar s V w t +
    (1 - c) * (-2 * t ^ 2 + J * (t ^ 2 - 1)) +
    K0 * (1 - d) * (t ^ 2 - w ^ 2)

/-! ### 2. Pure-Mathlib Definitions for §§6–15 -/

/-- Eisenstein integers `ℤ[ω]` (`ω² + ω + 1 = 0`) represented as pairs `(a, b) ↦ a + b ω` (§5.3). -/
@[ext]
structure EisensteinInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

/-- Multiplication in `ℤ[ω]` using `ω² = -1 - ω`. -/
@[expose] def eisensteinMul (x y : EisensteinInt) : EisensteinInt :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩

/-- Norm `N(a + b ω) = a² - a b + b²` in `ℤ[ω]`. -/
@[expose] def eisensteinNorm (x : EisensteinInt) : ℤ :=
  x.re ^ 2 - x.re * x.im + x.im ^ 2

/-- Reduction of `ℤ[ω]` modulo `3` into `ZMod 3 × ZMod 3`. -/
@[expose] def eisensteinMod3 (x : EisensteinInt) : ZMod 3 × ZMod 3 :=
  ((x.re : ZMod 3), (x.im : ZMod 3))

/-- The six units `{1, -1, ω, -ω, -1 - ω, 1 + ω}` of `ℤ[ω]` (§5.3). -/
@[expose] def eisensteinUnit : Fin 6 → EisensteinInt
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨-1, 0⟩
  | ⟨2, _⟩ => ⟨0, 1⟩
  | ⟨3, _⟩ => ⟨0, -1⟩
  | ⟨4, _⟩ => ⟨-1, -1⟩
  | ⟨5, _⟩ => ⟨1, 1⟩

/-- Conjugacy-class weighted average on `A₅` (`1, 15, 20, 12, 12` out of `60`, §15.4). -/
@[expose] noncomputable def a5ClassAvg (v : Fin 5 → ℝ) : ℝ :=
  (1 * v 0 + 15 * v 1 + 20 * v 2 + 12 * v 3 + 12 * v 4) / 60

/-- Semicircle density `√(4 - x²) / (2 π)` on `[-2, 2]` (§1.3, §6.7). -/
@[expose] noncomputable def semicircleDensity (x : ℝ) : ℝ :=
  Real.sqrt (4 - x ^ 2) / (2 * Real.pi)

/-- Elementary-abelian `p`-section action condition from Theorem L (§13.1, items 1–2):
for a finite group `H` acting on simple factors of prime characteristic `p`, every 2-element acts
trivially in odd characteristic, every 3-element acts trivially in characteristic `> 3`, and the
cube of every 3-element acts trivially in characteristic `2`. -/
@[expose] def ThmLLayerActionCond {H A : Type*} [Group H] [Group A] (p : ℕ) (φ : H →* A) : Prop :=
  (Odd p → ∀ h : H, (∃ k : ℕ, h ^ (2 ^ k) = 1) → φ h = 1) ∧
  (3 < p → ∀ h : H, (∃ k : ℕ, h ^ (3 ^ k) = 1) → φ h = 1) ∧
  (p = 2 → ∀ h : H, (∃ k : ℕ, h ^ (3 ^ k) = 1) → φ (h ^ 3) = 1)

/-! ### 3. Abstract Conditional-Implication Interfaces (Theorems A–C, Corollary D, Theorems E–N) -/

/-- Abstract assumption-packaging interface for Theorem A (§1.1, §3).
Packages cited results (`[FLHS]` finiteness/modularity, `[BLGGT]` Thm. 5.4.1 & Lemma 2.2.2,
`[NT]` Thm. A) together with unformalized paper-specific steps of §§3.1–3.3 (Frattini supplement
construction `B = H^S` with solvable `H/B`, infinite torsion avoidance, quadratic twists, and
iterated closure disjointness). -/
structure ThmAInput where
  Field : Type
  Curve : Type
  JInv : Type
  baseF : Field
  avoidP : Field
  isTotallyReal : Field → Prop
  isFiniteOverF : Field → Prop
  degGtOne : Field → Prop
  isLinearlyDisjointFromPT : Field → Prop
  closureDisjointFromP : Field → Prop
  closureNonsolvable : Field → Prop
  /-- Paper-specific qualification (§3.2): `B = H^S` sits inside a totally real Galois auxiliary
  `H/F` with solvable relative group `H/B`, enabling `[BLGGT, Lemma 2.2.2]` descent/ascent. -/
  hasSolvableClosureStep : Field → Prop
  isNonCM : Curve → Prop
  jInvOf : Curve → JInv
  excJ : Set JInv
  /-- `[FLHS, §8]` + Faltings: the exceptional triple-failure `j`-set is finite. -/
  excJ_finite : excJ.Finite
  passesFLHS357 : Curve → Prop
  modularOver : Curve → Field → Prop
  strongAllSymPowersOver : Curve → Field → Prop
  strongAllSymPowersOnClosureAndSolvableFixed : Curve → Field → Prop
  /-- `[FLHS, Thms. 3–5, §8]`: every non-CM curve outside `excJ` passes a mod-`3,5,7` test (3.2). -/
  flhs_dichotomy : ∀ E : Curve, isNonCM E → jInvOf E ∉ excJ → passesFLHS357 E
  /-- `[BLGGT, Thm. 5.4.1]` + unformalized paper steps §§3.1–3.3 (Frattini supplement `B = H^S`,
  infinite torsion-compositum avoidance, quadratic twisting): supplies one constructed totally real
  `B/F` with `hasSolvableClosureStep B` modularizing all `excJ` models. -/
  blggt_frattini_field :
    ∃ B : Field,
      isTotallyReal B ∧ isFiniteOverF B ∧ degGtOne B ∧
      isLinearlyDisjointFromPT B ∧ closureDisjointFromP B ∧ closureNonsolvable B ∧
      hasSolvableClosureStep B ∧
      (∀ E : Curve, isNonCM E → jInvOf E ∈ excJ → modularOver E B)
  /-- `[FLHS, Thms. 3–4, Prop. 4.1]` + disjointness from `T_F`: passing a mod-`3,5,7` test persists
  over any totally real `B` disjoint from `P · T_F` and yields modularity over `B`. -/
  flhs_persistence_and_modularity :
    ∀ B : Field, isTotallyReal B → isLinearlyDisjointFromPT B →
      ∀ E : Curve, isNonCM E → passesFLHS357 E → modularOver E B
  /-- `[NT, Thm. A]` (on `B`) + `[BLGGT, Lemma 2.2.2]` / §2.3 corrected solvable descent (using
  `hasSolvableClosureStep B`): upgrades modularity on constructed `B` to strong symmetric powers on
  `B`, its normal closure, and solvable fixed fields. -/
  nt_strong_sym_powers :
    ∀ B : Field, isTotallyReal B → hasSolvableClosureStep B →
      ∀ E : Curve, isNonCM E → modularOver E B →
        strongAllSymPowersOver E B ∧ strongAllSymPowersOnClosureAndSolvableFixed E B
  /-- Sequence of fields `B_n` from §3.3. Each `B_n` is disjoint from `P · T_F`, and its normal
  closure is disjoint from `P` and from the compositum of all preceding closures. Interpret
  `closureChainStep n` as `B_n`. -/
  closureChainStep : ℕ → Field
  closureDisjointFromAllPrev : ℕ → Prop
  closureChain_step_ok : ∀ n : ℕ,
    isTotallyReal (closureChainStep n) ∧
    closureDisjointFromP (closureChainStep n) ∧
    isLinearlyDisjointFromPT (closureChainStep n) ∧
    closureDisjointFromAllPrev n ∧
    ∀ k < n, closureChainStep k ≠ closureChainStep n

/-- Abstract assumption-packaging interface for Theorem B (§1.2, §6).
Packages unformalized paper steps of §§6.1–6.6 (realization of mixed-signature fields, prescribed
product tower map, Fitting height maximum, permutation obstruction, joint torsion disjointness,
and Prop. 4.2 affine-step strong change). Existence of the sequence, actual product map, least
tower equality, absolute closure height, and relative joint image over `R` remain external. -/
structure ThmBInput where
  Field : Type
  Curve : Type
  FinGroup : Type
  baseB : Field
  prescribedD : ℕ → FinGroup
  prescribedJ : ℕ → FinGroup
  prescribedA : ℕ → ℕ
  prescribedA_ge3 : ∀ i : ℕ, 3 ≤ prescribedA i
  orderJ : ℕ → ℕ
  orderJ_coprime6 : ∀ i : ℕ, Nat.Coprime (orderJ i) 6
  isNonCM : Curve → Prop
  isSolvableRealOrCM : Field → Prop
  compE : Finset ℕ → Field
  compL : Finset ℕ → Field
  compM : Finset ℕ → Field
  compX : Finset ℕ → Field
  isMixedOverEveryRealPlace : Field → Prop
  isMinimalNormalClosure : Field → Field → Prop
  fittingHeightOverReal : Field → ℕ
  galMapMatchesPrescribed : Finset ℕ → Prop
  permCharOutsideTowerSpanOverB : Finset ℕ → Prop
  permCharOutsideTowerSpanOverF : Finset ℕ → Prop
  permCharOutsideTowerSpanOverX : Finset ℕ → Prop
  allLDisjointFromTF : Prop
  noNewPrimeIsogeny : Curve → Prop
  existingIsogeniesRetained : Curve → Prop
  inIntervalEMR : Field → Finset ℕ → Field → Prop
  isTowerOver : Field → Field → Prop
  galMRoverESplits : Finset ℕ → Field → Prop
  genuineCuspidalAllSymPowers : Curve → Field → Prop
  /-- Unformalized §§6.1–6.5 composita height, mixed signature, closure, and tower obstruction. -/
  single_position_height : ∀ i : ℕ, fittingHeightOverReal (compL {i}) = prescribedA i
  composita_height_max : ∀ I : Finset ℕ, I.Nonempty →
    fittingHeightOverReal (compL I) = I.sup prescribedA
  composita_mixed_and_closure : ∀ I : Finset ℕ, I.Nonempty →
    isMixedOverEveryRealPlace (compE I) ∧ isMinimalNormalClosure (compL I) (compE I) ∧
    galMapMatchesPrescribed I
  composita_tower_obstruction : ∀ I : Finset ℕ, I.Nonempty →
    permCharOutsideTowerSpanOverB I ∧ permCharOutsideTowerSpanOverF I ∧
    ((∃ i ∈ I, 1 < orderJ i) → permCharOutsideTowerSpanOverX I)
  joint_torsion_disjoint : allLDisjointFromTF
  /-- Paper §1.2 part 3: torsion disjointness preserves isogenies for ALL original elliptic curves
  over `F` (no non-CM restriction on isogeny preservation). -/
  torsion_disjoint_preserves_isogenies :
    allLDisjointFromTF → ∀ E : Curve,
      noNewPrimeIsogeny E ∧ existingIsogeniesRetained E
  /-- Unformalized §§6.5–6.6 + Prop. 4.2 affine-step strong change over `E ⊆ Y ⊆ MR` and towers. -/
  interval_galois_product : ∀ I : Finset ℕ, I.Nonempty → ∀ R : Field, isSolvableRealOrCM R →
    galMRoverESplits I R
  interval_strong_change : ∀ I : Finset ℕ, I.Nonempty → ∀ R : Field, isSolvableRealOrCM R →
    ∀ Y : Field, inIntervalEMR Y I R →
      ∀ E : Curve, isNonCM E → genuineCuspidalAllSymPowers E Y
  tower_persistence : ∀ Y T : Field, isTowerOver T Y →
    ∀ E : Curve, isNonCM E → genuineCuspidalAllSymPowers E Y → genuineCuspidalAllSymPowers E T

/-- Abstract assumption-packaging interface for Theorem C (§1.2, §6.6).
Fixes `R/F` before constructing the sequence and models the automorphy + finite-list isogeny
assertions (omitting parts 1, 2, and global torsion disjointness of Theorem B, which remain
external). Base-interval conclusions do not require a separate tower witness. -/
structure ThmCInput where
  Field : Type
  EllCurve : Type
  HilbForm : Type
  baseF : Field
  fixedR : Field
  isModularNonCM : EllCurve → Prop
  isRegularAlgNonCMHilb : HilbForm → Prop
  detWeight : HilbForm → ℕ
  coeffDegOverCyclo : HilbForm → ℕ → ℕ
  orderJ : ℕ → ℕ
  orderJ_coprime6 : ∀ i : ℕ, Nat.Coprime (orderJ i) 6
  inInterval : Field → Finset ℕ → Prop
  isTowerOver : Field → Field → Prop
  ellStrongSymPowers : EllCurve → Field → Prop
  hilbStrongSymPowers : HilbForm → Field → Prop
  /-- Finite-list prime-isogeny preservation over `LR` (the construction may depend on `S`). -/
  preservesPrimeIsogenyLines : Finset EllCurve → Prop
  /-- `[NT, Thm. A]` + unformalized §6.6 original-base affine change for modular non-CM curves. -/
  ell_interval_change : ∀ I : Finset ℕ, I.Nonempty → ∀ Y : Field, inInterval Y I →
    ∀ E : EllCurve, isModularNonCM E → ellStrongSymPowers E Y
  ell_tower_persist : ∀ Y T : Field, isTowerOver T Y →
    ∀ E : EllCurve, isModularNonCM E → ellStrongSymPowers E Y → ellStrongSymPowers E T
  /-- `[Se72]` + perfection of `SL₂(𝔽_ℓ)`: finite-list prime-isogeny preservation over `LR`. -/
  ell_finite_isogeny_preserve : ∀ S : Finset EllCurve,
    (∀ E ∈ S, isModularNonCM E) → preservesPrimeIsogenyLines S
  /-- Unformalized §§4.4 & 6.6 Hilbert strong change: `J_i = 1`, or odd `w` with `[K(ζ_r):K] > 2`. -/
  hilb_interval_change_trivialJ : ∀ I : Finset ℕ, I.Nonempty →
    (∀ i ∈ I, orderJ i = 1) → ∀ Y : Field, inInterval Y I →
    ∀ f : HilbForm, isRegularAlgNonCMHilb f → hilbStrongSymPowers f Y
  hilb_interval_change_oddWeight : ∀ I : Finset ℕ, I.Nonempty →
    ∀ Y : Field, inInterval Y I → ∀ f : HilbForm, isRegularAlgNonCMHilb f →
    Odd (detWeight f) →
    (∀ i ∈ I, ∀ r : ℕ, Nat.Prime r → r ∣ orderJ i → 2 < coeffDegOverCyclo f r) →
    hilbStrongSymPowers f Y
  hilb_tower_persist : ∀ Y T : Field, isTowerOver T Y →
    ∀ f : HilbForm, isRegularAlgNonCMHilb f → hilbStrongSymPowers f Y → hilbStrongSymPowers f T

/-- Abstract assumption-packaging interface for Corollary D (§1.3, §6.7).
Packages Rankin–Selberg theory (`[Co, JS, JPS, GS]`) together with unformalized paper steps of
§§2.4 & 6.7 (Brauer finite-twist projection, subnormal higher-rank twists, relative finite-twist
prime cancellation, and Chebotarev passage to the joint Sato–Tate semicircle law). Pair
finite-twist assertions and determinant-conditioned Hilbert laws remain outside this scheme. -/
structure CorDInput where
  Field : Type
  Curve : Type
  NativeCusp : Type
  NativeLine : Type
  FiniteTwist : Type
  isTowerField : Field → Prop
  isNonCM : Curve → Prop
  geomNonIsogenous : Curve → Curve → Prop
  hasStrongSymPowers : Curve → Field → Prop
  rankOf : NativeCusp → ℕ
  isTranslatedDual : Curve → ℕ → NativeCusp → NativeLine → Prop
  hasCompletedRankinEqStrip : Curve → ℕ → NativeCusp → NativeLine → Field → Prop
  isEntireRankin : Curve → ℕ → NativeCusp → NativeLine → Field → Prop
  pairEntireExteriorUnit : Curve → Curve → ℕ → ℕ → NativeLine → Field → Prop
  isPosMonomialSum : FiniteTwist → Prop
  isSubnormalLineIndSum : FiniteTwist → Prop
  finiteTwistMeromorphicEq : Curve → ℕ → NativeLine → FiniteTwist → Field → Prop
  finiteTwistEntire : Curve → ℕ → NativeLine → FiniteTwist → Field → Prop
  higherRankSubnormalTwistEq : Curve → ℕ → NativeCusp → FiniteTwist → Field → Prop
  jointSatoTateSemicircle : Curve → Curve → Field → Prop
  /-- `[Co, JS, JPS, GS]`: completed Rankin equation & strip bounds, entire away from dual pole. -/
  rankin_completed : ∀ T : Field, isTowerField T → ∀ E : Curve, isNonCM E →
    hasStrongSymPowers E T → ∀ m : ℕ, 1 ≤ m → ∀ Θ : NativeCusp, ∀ ξ : NativeLine,
      hasCompletedRankinEqStrip E m Θ ξ T ∧
      (¬ isTranslatedDual E m Θ ξ → isEntireRankin E m Θ ξ T)
  /-- Unformalized §2.3 + §6.7: independent pair entireness for `m₁ + m₂ > 0` with native line. -/
  independent_pair_entire : ∀ T : Field, isTowerField T →
    ∀ E₁ E₂ : Curve, isNonCM E₁ → isNonCM E₂ → geomNonIsogenous E₁ E₂ →
    hasStrongSymPowers E₁ T → hasStrongSymPowers E₂ T →
    ∀ m₁ m₂ : ℕ, 0 < m₁ + m₂ → ∀ ξ : NativeLine,
      pairEntireExteriorUnit E₁ E₂ m₁ m₂ ξ T
  /-- Unformalized §6.7 Brauer projection and subnormal line-induction twist steps. -/
  brauer_finite_twist : ∀ T : Field, isTowerField T → ∀ E : Curve, isNonCM E →
    hasStrongSymPowers E T → ∀ m : ℕ, 1 ≤ m → ∀ ξ : NativeLine, ∀ τ : FiniteTwist,
      finiteTwistMeromorphicEq E m ξ τ T ∧
      (isPosMonomialSum τ → finiteTwistEntire E m ξ τ T)
  subnormal_higher_rank_twist : ∀ T : Field, isTowerField T → ∀ E : Curve, isNonCM E →
    hasStrongSymPowers E T → ∀ m : ℕ, 1 ≤ m → ∀ Θ : NativeCusp, ∀ τ : FiniteTwist,
      isSubnormalLineIndSum τ → higherRankSubnormalTwistEq E m Θ τ T
  /-- Unformalized paper step (§§2.4 & 6.7): combines pair entireness with relative finite twists,
  Wiener–Ikehara prime cancellation, Chebotarev density, and Chebyshev semicircle orthonormality
  to yield the joint Sato–Tate product semicircle law. -/
  semicircle_law_from_vanishing_moments :
    ∀ T : Field, isTowerField T → ∀ E₁ E₂ : Curve, isNonCM E₁ → isNonCM E₂ →
    geomNonIsogenous E₁ E₂ →
    (∀ m₁ m₂ : ℕ, 0 < m₁ + m₂ → ∀ ξ : NativeLine, pairEntireExteriorUnit E₁ E₂ m₁ m₂ ξ T) →
    jointSatoTateSemicircle E₁ E₂ T

/-- Abstract assumption-packaging interface for Theorem E (§7.1–7.3).
Packages unformalized paper steps of §§7.1–7.3 (`X₀(25)` genus-0 quotient, Kummer cover `B_a`,
cofinite no-isogeny over finite `B/F`, and cofinite strong interval changes + no prime isogeny
over `LR` for arbitrary totally real/CM Galois `R/F`). Distinct embeddings of a single curve remain
outside this abstract scheme. -/
structure ThmEInput where
  Field : Type
  Curve : Type
  baseF : Field
  seq : ℕ → Curve
  isNonCM : Curve → Prop
  allEmbeddingsNonIsog : ℕ → ℕ → Prop
  isFiniteOverF : Field → Prop
  isRealOrCMGalois : Field → Prop
  hasPrimeIsogenyOver : Curve → Field → Prop
  /-- Paper §7.3: prime-isogeny predicate over `LR` (compositum with constructed mixed closure). -/
  hasPrimeIsogenyOverLR : Curve → Field → Prop
  hasStrongIntervalChangesOverLR : Curve → Field → Prop
  seq_nonCM : ∀ i : ℕ, isNonCM (seq i)
  seq_pairwise_nonisog : ∀ i j : ℕ, i ≠ j → allEmbeddingsNonIsog i j
  cofinite_no_isogeny : ∀ B : Field, isFiniteOverF B →
    ∃ N : ℕ, ∀ i ≥ N, ¬ hasPrimeIsogenyOver (seq i) B
  nonsolvable_R_cofinite : ∀ R : Field, isRealOrCMGalois R →
    ∃ N : ℕ, ∀ i ≥ N,
      hasStrongIntervalChangesOverLR (seq i) R ∧ ¬ hasPrimeIsogenyOverLR (seq i) R

/-- Abstract assumption-packaging interface for Theorem F (§7.4–7.5).
Fixed external sequence `seq` and sparse prime set `exceptionalPrimes` (`Nat.Prime p ∧ 5 < p`);
derives prime-isogeny exclusion over `B ∏_{j ≠ i} D_j` from BOTH the tail Cartesian product `(7.6)`
AND the separate all-large-prime `SL₂` action fixing small data (covering reserved primes in
`exceptionalPrimes`, per §7.4). -/
structure ThmFInput where
  Field : Type
  Curve : Type
  seq : ℕ → Curve
  exceptionalPrimes : Set ℕ
  isFiniteOverF : Field → Prop
  noPrimeIsogenyOverOtherDivisions : ℕ → Field → Prop
  tailContainsFullCartesianProduct : ℕ → Field → Prop
  largePrimeSL2FixesSmallData : ℕ → Field → Prop
  excPrimes_prime_gt5 : ∀ p ∈ exceptionalPrimes, Nat.Prime p ∧ 5 < p
  excPrimes_summable : ∀ ε : ℝ, 0 < ε →
    Summable (fun p : exceptionalPrimes => ((p : ℕ) : ℝ) ^ (-ε))
  tail_cartesian_image : ∀ B : Field, isFiniteOverF B →
    ∃ i₀ : ℕ, tailContainsFullCartesianProduct i₀ B ∧ largePrimeSL2FixesSmallData i₀ B
  /-- Both `(7.6)` (for `2, 3, 5` and `ℓ ∉ P`) AND the separate all-large-prime `SL₂` action
  (covering reserved primes `ℓ ∈ P`) enter the exclusion of all prime-degree isogenies. -/
  cartesian_excludes_isogenies : ∀ B : Field, ∀ i₀ : ℕ,
    tailContainsFullCartesianProduct i₀ B →
    largePrimeSL2FixesSmallData i₀ B →
    ∀ i ≥ i₀, noPrimeIsogenyOverOtherDivisions i B

/-- Abstract assumption-packaging interface for Theorem G (§8).
Packages unformalized §§8.1–8.6 constructions for every `h ≥ 4` and prime list `p_i > 3`,
enforcing `Function.Injective (nonnormalZ h ps)` for infinitely many distinct `Z`, interval
automorphy & tower Rankin products, and the §8.6 obstruction on interval fields `Y` (where
`admitsXCModel Y` means `Y = X C` with `F ⊆ X` and `C ⊄ X`). -/
structure ThmGInput where
  Field : Type
  Curve : Type
  baseF : Field
  prescribedR : Field
  seq : ℕ → Curve
  nonnormalZ : ℕ → List ℕ → ℕ → Field
  nonnormalZ_inj : ∀ h : ℕ, 4 ≤ h → ∀ ps : List ℕ, (∀ p ∈ ps, Nat.Prime p ∧ 3 < p) →
    Function.Injective (nonnormalZ h ps)
  isTotallyImagNonCM : Field → Prop
  disjointFromR : Field → Prop
  fittingHeightOverReal : Field → ℕ
  smallestTowerDeg3 : Field → Prop
  permCharOutsideTowerSpan : Field → Prop
  galZDRoverZMatches : Field → Prop
  inIntervalZDR : Field → Field → Prop
  isTowerOver : Field → Field → Prop
  noPrimeIsogeny : Curve → Field → Prop
  genuineCuspidalAllSymPowers : Curve → Field → Prop
  hasRankinOnTower : Curve → Field → Prop
  /-- Represents `Y = X C` with `F ⊆ X` and `C ⊄ X` (§8.6). -/
  admitsXCModel : Field → Prop
  containsZD : Field → Field → Prop
  construct_Z : ∀ h : ℕ, 4 ≤ h → ∀ ps : List ℕ, (∀ p ∈ ps, Nat.Prime p ∧ 3 < p) →
    ∀ idx : ℕ,
      let Z := nonnormalZ h ps idx
      isTotallyImagNonCM Z ∧ disjointFromR Z ∧ fittingHeightOverReal Z = h - 1 ∧
      smallestTowerDeg3 Z ∧ permCharOutsideTowerSpan Z ∧ galZDRoverZMatches Z
  interval_automorphy : ∀ h : ℕ, 4 ≤ h → ∀ ps : List ℕ, (∀ p ∈ ps, Nat.Prime p ∧ 3 < p) →
    ∀ idx : ℕ, ∀ Y : Field, inIntervalZDR Y (nonnormalZ h ps idx) →
      ∀ i : ℕ, noPrimeIsogeny (seq i) Y ∧ genuineCuspidalAllSymPowers (seq i) Y
  tower_rankin : ∀ Y T : Field, isTowerOver T Y → ∀ i : ℕ,
    genuineCuspidalAllSymPowers (seq i) Y → hasRankinOnTower (seq i) T
  xc_requires_ZD : ∀ Z Y : Field, inIntervalZDR Y Z → admitsXCModel Y → containsZD Y Z

/-- Abstract assumption-packaging interface for Theorem H (§9.1).
Packages the chosen convergence exponent `a ∈ (1/2, 1)` of the variance product `D_m²` (not
necessarily the exact abscissa, which may be `≤ 1/2`) and the unformalized Cauchy–Schwarz /
Landau analytic continuation step into `Re s > (1 + a)/2`. -/
structure ThmHInput where
  Field : Type
  NativeCusp : Type
  baseX : Field
  isTowerOverX : Field → Prop
  hasOddComparison : Prop
  /-- Chosen convergence exponent `a_m ∈ (1/2, 1)` for the variance series (9.2). -/
  chosenVarianceExp : ℕ → ℝ
  chosenVarianceExp_bounds : ∀ m : ℕ, 1 ≤ m →
    (1 / 2 : ℝ) < chosenVarianceExp m ∧ chosenVarianceExp m < 1
  meromorphicInHalfPlane : ℕ → NativeCusp → Field → ℝ → Prop
  holomorphicUnitTimesCandidate : ℕ → NativeCusp → Field → ℝ → Prop
  unitOnClosedRightHalfPlane : ℕ → NativeCusp → Field → Prop
  isTranslatedCandidateDual : ℕ → NativeCusp → Field → Prop
  holomorphicThroughoutHalfPlane : ℕ → NativeCusp → Field → ℝ → Prop
  odd_comparison_valid : hasOddComparison
  cauchy_schwarz_halfplane :
    hasOddComparison → ∀ m : ℕ, 1 ≤ m → ∀ a : ℝ, (1 / 2 : ℝ) < a → a < 1 →
      a = chosenVarianceExp m →
      ∀ T : Field, isTowerOverX T → ∀ Θ : NativeCusp,
        meromorphicInHalfPlane m Θ T ((1 + a) / 2) ∧
        holomorphicUnitTimesCandidate m Θ T ((1 + a) / 2) ∧
        (¬ isTranslatedCandidateDual m Θ T →
          holomorphicThroughoutHalfPlane m Θ T ((1 + a) / 2) ∧
          unitOnClosedRightHalfPlane m Θ T)

/-- Abstract assumption-packaging interface for Theorem I (§9.2).
Packages the 4-step descent chain from odd comparison `M/X` + prime-to-3 tower `Q/X`:
good degree-1 tensor-trace agreement -> phase-lemma all-good upgrade -> positive-form exceptional
place upgrade -> cyclic tower strong realization (fixed-`m` refinement remains external). -/
structure ThmIInput where
  Field : Type
  baseX : Field
  oddM : Field
  secondQ : Field
  degM : ℕ
  degQ : ℕ
  degM_odd : Odd degM
  degQ_not_dvd3 : ¬ 3 ∣ degQ
  isTowerOverX : Field → Prop
  hasGenuineBinaryOnX : Prop
  hasOddCompUpTo : ℕ → Prop
  hasSecondCompAt : ℕ → Prop
  /-- Good degree-1 tensor-trace agreement `U(S_m - P_m)` (including zero binary trace, §9.2). -/
  goodDegOneTensorTraceMatches : ℕ → Prop
  allGoodPlacesMatch : ℕ → Prop
  allExceptionalPlacesMatch : ℕ → Prop
  genuineStrongOnTower : ℕ → Field → Prop
  binary_valid : hasGenuineBinaryOnX
  odd_comp_valid : ∀ m : ℕ, 1 ≤ m → hasOddCompUpTo (max 4 (2 * m))
  second_comp_valid : ∀ m : ℕ, 1 ≤ m → hasSecondCompAt m
  cube_root_step : ∀ m : ℕ, 1 ≤ m → hasGenuineBinaryOnX → hasOddCompUpTo (max 4 (2 * m)) →
    hasSecondCompAt m → Odd degM → ¬ 3 ∣ degQ → goodDegOneTensorTraceMatches m
  phase_upgrade : ∀ m : ℕ, 1 ≤ m → goodDegOneTensorTraceMatches m → allGoodPlacesMatch m
  positive_form_upgrade : ∀ m : ℕ, 1 ≤ m → allGoodPlacesMatch m → allExceptionalPlacesMatch m
  tower_upgrade : ∀ m : ℕ, 1 ≤ m → allExceptionalPlacesMatch m →
    ∀ T : Field, isTowerOverX T → genuineStrongOnTower m T

/-- Abstract assumption-packaging interface for Theorem J (§10).
Packages the unformalized §§10.1–10.5 deduction from a character satisfying `(10.1)` (or a cyclic
`ℓ`-isogeny at an inert prime `ℓ ≥ 5` over `X'`) to the single ternary functional equation. -/
structure ThmJInput where
  Field : Type
  TernaryCusp : Type
  NativeLine : Type
  FiniteChar : Type
  isTowerOverX : Field → Prop
  satisfies10_1 : ℕ → FiniteChar → Prop
  hasCyclicIsogenyAt : ℕ → Prop
  isogenyYieldsChar : ∀ ℓ : ℕ, Nat.Prime ℓ → 5 ≤ ℓ → ℓ % 3 = 2 →
    hasCyclicIsogenyAt ℓ → ∃ ν : FiniteChar, ∀ m : ℕ, 1 ≤ m → satisfies10_1 m ν
  isTranslatedDualM2 : TernaryCusp → NativeLine → Field → Prop
  hasSingleTernaryEq : ℕ → TernaryCusp → NativeLine → Field → Prop
  unitOnBothExteriors : ℕ → TernaryCusp → NativeLine → Field → Prop
  char_implies_ternary_eq : ∀ m : ℕ, 1 ≤ m → ∀ ν : FiniteChar, satisfies10_1 m ν →
    ∀ T : Field, isTowerOverX T → ∀ Θ : TernaryCusp, ∀ ξ : NativeLine,
      hasSingleTernaryEq m Θ ξ T ∧
      ((m = 2 → ¬ isTranslatedDualM2 Θ ξ T) → unitOnBothExteriors m Θ ξ T)

/-- Abstract assumption-packaging interface for Theorem K (§11).
Packages the unformalized §§11.1–11.7 angular-tower equations for dimension-zero virtual
representations of `G_{n,T} = Gal(T B_n / T)`. Here `hasCompletedEqAndUnits` encodes meromorphic
continuation, functional equation, and exterior units allowing the ordinary Rankin pole orders at
`m = 2`, and `trivMinusReg` is an abstract zero-dimensional representative of `|G_{n,T}|·1 - Reg`. -/
structure ThmKInput where
  Field : Type
  TernaryCusp : Type
  NativeLine : Type
  VirtualRep : ℕ → Field → Type
  isTowerOverX : Field → Prop
  dimOf : ∀ {n : ℕ} {T : Field}, VirtualRep n T → ℤ
  galOrder : ℕ → Field → ℕ
  galOrder_pos : ∀ n : ℕ, ∀ T : Field, 1 ≤ galOrder n T
  /-- Abstract dimension-zero representative corresponding to `|G_{n,T}| · 1 - Reg_{G_{n,T}}`. -/
  trivMinusReg : ∀ (n : ℕ) (T : Field), VirtualRep n T
  dim_trivMinusReg : ∀ n : ℕ, ∀ T : Field, dimOf (trivMinusReg n T) = 0
  /-- Completed equation & exterior units, allowing ordinary Rankin pole orders at `m = 2`. -/
  hasCompletedEqAndUnits : ∀ (n : ℕ), ℕ → ∀ (T : Field),
    TernaryCusp → NativeLine → VirtualRep n T → Prop
  dim_zero_eq : ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ), 1 ≤ m → ∀ T : Field, isTowerOverX T →
    ∀ Θ : TernaryCusp, ∀ ξ : NativeLine, ∀ f : VirtualRep n T,
      dimOf f = 0 → hasCompletedEqAndUnits n m T Θ ξ f

/-- Abstract assumption-packaging interface for Theorem L (§13.1–13.4, Parts 1–3 only).
Packages the unformalized §§13.2–13.4 odd-comparison reduction and relative character lattice steps
for Parts 1–3 of Theorem L (Part 4 has a weaker hypothesis and remains outside this scheme). -/
structure ThmLInput where
  Field : Type
  NativeLine : Type
  FiniteTwistP : Type
  VirtualCharG : Type
  isTowerOverE : Field → Prop
  layerActionOK : Prop
  hasChar10_1 : Prop
  vanishesOnN0 : VirtualCharG → Prop
  part1SingleAndBinaryEq : ℕ → NativeLine → FiniteTwistP → Field → Prop
  part2Sym2Eq : ℕ → NativeLine → FiniteTwistP → Field → Prop
  part3UncondSym2Eq : ℕ → NativeLine → VirtualCharG → Field → Prop
  layer_cond_holds : layerActionOK
  deduce_part1 : layerActionOK → ∀ T : Field, isTowerOverE T → ∀ m : ℕ, 1 ≤ m →
    ∀ ξ : NativeLine, ∀ τ : FiniteTwistP, part1SingleAndBinaryEq m ξ τ T
  deduce_part2 : layerActionOK → hasChar10_1 → ∀ T : Field, isTowerOverE T → ∀ m : ℕ, 1 ≤ m →
    ∀ ξ : NativeLine, ∀ τ : FiniteTwistP, part2Sym2Eq m ξ τ T
  deduce_part3 : layerActionOK → ∀ T : Field, isTowerOverE T → ∀ m : ℕ, 1 ≤ m →
    ∀ ξ : NativeLine, ∀ f : VirtualCharG, vanishesOnN0 f → part3UncondSym2Eq m ξ f T

/-- Abstract assumption-packaging interface for Theorem M (§13.5).
Packages the unformalized §13.5 moving-prime exclusion, layer-action hypotheses, variance step,
and passage to joint signed Sato–Tate class means (actual layer tests and construction remain
external). -/
structure ThmMInput where
  Field : Type
  NativeLine : Type
  FiniteTwist : Type
  isTowerOverE : Field → Prop
  movingPrimeCond : Prop
  twoElemsTrivialOddChar : Prop
  threeElemsInKernelTrivialNon3 : Prop
  hasPairCompletedEq : ℕ → ℕ → FiniteTwist → NativeLine → Field → Prop
  jointSignedSatoTate : Field → Prop
  moving_holds : movingPrimeCond
  two_holds : twoElemsTrivialOddChar
  three_holds : threeElemsInKernelTrivialNon3
  deduce_pairs : movingPrimeCond → twoElemsTrivialOddChar → threeElemsInKernelTrivialNon3 →
    ∀ T : Field, isTowerOverE T → ∀ m n : ℕ, 0 < m + n →
      ∀ τ : FiniteTwist, ∀ ξ : NativeLine, hasPairCompletedEq m n τ ξ T
  deduce_sato_tate : ∀ T : Field, isTowerOverE T →
    (∀ m n : ℕ, 0 < m + n → ∀ τ : FiniteTwist, ∀ ξ : NativeLine,
      hasPairCompletedEq m n τ ξ T) → jointSignedSatoTate T

/-- Abstract assumption-packaging interface for Theorem N (§15.4–15.5).
Fixes the binary icosahedral twist `S` externally and packages the unformalized §15.5 analytic
entireness arguments in the two degree regimes (`m ≥ 3` via `Θ ⊠ S`, and `m ∈ {1, 2}` via
`P_m ⊠ S`) plus ordinary `A₅` variants 1–3 (`m ≠ k` in item 3; the `m = k` degree-zero pole case
is omitted from this scheme). -/
structure ThmNInput where
  Field : Type
  TernaryCusp : Type
  NativeLine : Type
  OrdinaryTwist : Type
  isTowerOverX : Field → Prop
  isCyclicCubicInduced : TernaryCusp → Prop
  entireIcosahedralTernary : ℕ → TernaryCusp → NativeLine → Field → Prop
  entireOrdinaryNoTheta : ℕ → NativeLine → OrdinaryTwist → Field → Prop
  entireOrdinaryCyclicTernary : ℕ → TernaryCusp → NativeLine → OrdinaryTwist → Field → Prop
  entireSameCurveProduct : ℕ → ℕ → NativeLine → OrdinaryTwist → Field → Prop
  high_deg_entire : ∀ T : Field, isTowerOverX T → ∀ m : ℕ, 3 ≤ m →
    ∀ Θ : TernaryCusp, ∀ ξ : NativeLine, entireIcosahedralTernary m Θ ξ T
  low_deg_entire : ∀ T : Field, isTowerOverX T → ∀ m : ℕ, 1 ≤ m → m ≤ 2 →
    ∀ Θ : TernaryCusp, ∀ ξ : NativeLine, entireIcosahedralTernary m Θ ξ T
  ordinary_item1 : ∀ T : Field, isTowerOverX T → ∀ m : ℕ, 1 ≤ m →
    ∀ ξ : NativeLine, ∀ τ : OrdinaryTwist, entireOrdinaryNoTheta m ξ τ T
  ordinary_item2 : ∀ T : Field, isTowerOverX T → ∀ m : ℕ, 1 ≤ m →
    ∀ Θ : TernaryCusp, isCyclicCubicInduced Θ →
    ∀ ξ : NativeLine, ∀ τ : OrdinaryTwist, entireOrdinaryCyclicTernary m Θ ξ τ T
  ordinary_item3 : ∀ T : Field, isTowerOverX T → ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → m ≠ k →
    ∀ ξ : NativeLine, ∀ τ : OrdinaryTwist, entireSameCurveProduct m k ξ τ T

end UniformPotentialModularity
