-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.CommonExtension
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Linearization
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.PGL
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.RepresentationGroup
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.SchurMultiplier

import Mathlib.Tactic

public section

/-!
# Sections 15.4–15.5: Projective Linearization, Schur Representation Groups, and Central Covers

Uses `TauCeti`'s projective representation theory (`PGL`, `Linearization`, `RepresentationGroup`,
`CommonExtension`, `SchurMultiplier`) to formalize standalone finite-group central-cover and
linearization mechanisms relevant to §§15.4–15.5 (Theorem N):

1. `pgl_linearization_via_schur_representation_group`: Every finite group `G` over an algebraically
   closed characteristic-zero field `k` admits a single finite central stem extension
   (`ker ≤ center`, `ker ≤ commutator`, bijective character transgression) linearizing every
   supplied projective action `q : G →* PGL(ι, k)` (including trivial `q`) with scalar central
   kernel action.
2. `pgl_simultaneous_linearization_pair_via_stem_cover`: Simultaneous linearization of any supplied
   pair `q₁, q₂ : G →* PGL(ι, k)` (which may coincide or be trivial) over one finite central stem
   cover.
3. `pgl_linearization_via_common_extension`: Existence of a lift on the canonical common central
   extension `TauCeti.projectiveLiftingFactorSet k G` for any `q : G →* PGL(ι, k)` (the lift
   itself need not be canonical).
4. `central_extension_fiber_product_projection`: The fiber product `J ≤ Q × E₁ × E₂` of three
   central extensions over `G` surjects onto `G`, `Q`, `E₁`, `E₂` with central kernel in `J`.
5. `pgl_lift_scalar_uniqueness`: Any two linear lifts `π₁, π₂ : H →* GL(ι, k)` of the same
   projective action differ by a unique abstract homomorphism `η : H →* kˣ` (no topology or
   finiteness conclusion is asserted for arbitrary `H`).
6. `icosahedral_a5_stem_linearization`: Finite central stem extension linearizing every supplied
   `alternatingGroup (Fin 5) →* PGL(Fin 2, ℂ)` action (without constructing the two faithful
   icosahedral actions, proving kernel order `2`, identifying the cover with `2.A₅`, proving
   Eq. (15.5), or constructing Tate Galois lifts).

Scope boundary: these standalone finite-group results do not remove any analytic transfer or full
baseline interface premise from the standalone pure-Mathlib library.
-/

namespace UniformPotentialModularityTauCeti

open TauCeti
open scoped MatrixGroups

attribute [local instance] trivialMulDistribMulAction

private lemma projGenLinGroup_mk_toGL_trans_smulOfUnit
    {k : Type*} {ι : Type*} [CommRing k] [Fintype ι] [DecidableEq ι]
    (e : (ι → k) ≃ₗ[k] (ι → k)) (u : kˣ) :
    Matrix.ProjGenLinGroup.mk
      ((Pi.basisFun k ι).toGL (e.trans (LinearEquiv.smulOfUnit u))) =
      Matrix.ProjGenLinGroup.mk ((Pi.basisFun k ι).toGL e) := by
  rw [← LinearEquiv.mul_eq_trans, map_mul, Module.Basis.toGL_smulOfUnit]
  apply Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨u⁻¹, ?_⟩
  apply Units.ext
  have hsc1 : ((Matrix.GeneralLinearGroup.scalar ι u : Matrix.GeneralLinearGroup ι k) :
      Matrix ι ι k) = Matrix.diagonal (fun _ : ι => (u : k)) := rfl
  have hsc2 : ((Matrix.GeneralLinearGroup.scalar ι u⁻¹ : Matrix.GeneralLinearGroup ι k) :
      Matrix ι ι k) = Matrix.diagonal (fun _ : ι => ((u⁻¹ : kˣ) : k)) := rfl
  rw [Units.val_mul, Units.val_mul, hsc1, hsc2]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have huv : (u : k) * ((u⁻¹ : kˣ) : k) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc
    (u : k) * (((Pi.basisFun k ι).toGL e : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) i j *
        ((u⁻¹ : kˣ) : k)
        = ((u : k) * ((u⁻¹ : kˣ) : k)) *
            (((Pi.basisFun k ι).toGL e : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) i j := by
          ring
    _ = (((Pi.basisFun k ι).toGL e : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) i j := by
          rw [huv, one_mul]

private lemma toGL_smulOfUnit_val
    {k : Type*} {ι : Type*} [CommRing k] [Fintype ι] [DecidableEq ι] (u : kˣ) :
    (((Pi.basisFun k ι).toGL (LinearEquiv.smulOfUnit u) : Matrix.GeneralLinearGroup ι k) :
      Matrix ι ι k) = (u : k) • (1 : Matrix ι ι k) := by
  rw [Module.Basis.toGL_smulOfUnit]
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.scalar_apply]
  · simp [Matrix.scalar_apply, h]

/-- **Universal Schur Stem-Cover Linearization (§15.4):** Every finite group `G` over an
algebraically closed characteristic-zero field `k` has a finite central stem extension
`α : FactorSet G M` (`ker ≤ center`, `ker ≤ commutator`, bijective character transgression) that
linearizes every projective representation `q : G →* PGL(ι, k)` to a genuine linear representation
`π : α.Extension →* GL(ι, k)` acting on the central kernel by a scalar character `χ : M →* kˣ`. -/
theorem pgl_linearization_via_schur_representation_group
    (k G : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] :
    ∃ (M : Type) (_ : CommGroup M) (_ : Finite M) (α : FactorSet G M),
      (FactorSet.rightHom α).ker ≤ Subgroup.center α.Extension ∧
      (FactorSet.rightHom α).ker ≤ commutator α.Extension ∧
      Function.Bijective (α.characterTransgression (A := kˣ)) ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : G →* PGL(ι, k)),
        ∃ (π : α.Extension →* Matrix.GeneralLinearGroup ι k) (χ : M →* kˣ),
          (∀ x : α.Extension,
            Matrix.ProjGenLinGroup.mk (π x) = q (FactorSet.rightHom α x)) ∧
          (∀ a : M,
            ((π (FactorSet.inl α a) : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) =
              (χ a : k) • (1 : Matrix ι ι k)) := by
  obtain ⟨M, hMgrp, hMfin, α, hcenter, hcomm, hbij⟩ :=
    exists_finite_stem_factorSet_bijective_characterTransgression k G
  refine ⟨M, hMgrp, hMfin, α, hcenter, hcomm, hbij, ?_⟩
  intro ι _ _ q
  let b : Module.Basis ι k (ι → k) := Pi.basisFun k ι
  obtain ⟨ρ, β, hρ, htoPGL⟩ := MonoidHom.exists_isProjectiveRep_toPGL_eq q b
  obtain ⟨χ, c, π₀, hc1, hπ₀⟩ :=
    hρ.exists_linearization_of_characterTransgression_surjective α hbij.2
  let π : α.Extension →* Matrix.GeneralLinearGroup ι k := b.toGL.toMonoidHom.comp π₀
  refine ⟨π, χ.toMonoidHom, ?_, ?_⟩
  · intro x
    change Matrix.ProjGenLinGroup.mk (b.toGL (π₀ x)) = q (FactorSet.rightHom α x)
    rw [hπ₀ x, projGenLinGroup_mk_toGL_trans_smulOfUnit]
    rw [← IsProjectiveRep.toPGL_apply hρ b x.right, htoPGL, FactorSet.rightHom_apply]
  · intro a
    change ((b.toGL (π₀ (FactorSet.inl α a)) : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) =
      (χ a : k) • (1 : Matrix ι ι k)
    have h1 : π₀ (FactorSet.inl α a) = LinearEquiv.smulOfUnit (χ a) := by
      have hx := hπ₀ (FactorSet.inl α a)
      rw [FactorSet.inl_left, FactorSet.inl_right, hρ.map_one, hc1, mul_one] at hx
      apply LinearEquiv.ext
      intro v
      have hxv := congrArg (fun f : (ι → k) ≃ₗ[k] (ι → k) => f v) hx
      simpa using hxv
    rw [h1]
    exact toGL_smulOfUnit_val (χ a)

/-- **Simultaneous Linearization of a Pair of Projective Representations (§15.4):** Over a single
finite central stem cover `α : FactorSet G M`, any pair `q₁, q₂ : G →* PGL(ι, k)` simultaneously
lifts to genuine linear representations `π₁, π₂ : α.Extension →* GL(ι, k)` with central scalar
kernel characters `χ₁, χ₂ : M →* kˣ`. -/
theorem pgl_simultaneous_linearization_pair_via_stem_cover
    (k G : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    (ι : Type) [Fintype ι] [DecidableEq ι]
    (q₁ q₂ : G →* PGL(ι, k)) :
    ∃ (M : Type) (_ : CommGroup M) (_ : Finite M) (α : FactorSet G M)
      (π₁ π₂ : α.Extension →* Matrix.GeneralLinearGroup ι k) (χ₁ χ₂ : M →* kˣ),
      (FactorSet.rightHom α).ker ≤ Subgroup.center α.Extension ∧
      (FactorSet.rightHom α).ker ≤ commutator α.Extension ∧
      (∀ x : α.Extension, Matrix.ProjGenLinGroup.mk (π₁ x) = q₁ (FactorSet.rightHom α x)) ∧
      (∀ x : α.Extension, Matrix.ProjGenLinGroup.mk (π₂ x) = q₂ (FactorSet.rightHom α x)) ∧
      (∀ a : M, ((π₁ (FactorSet.inl α a) : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) =
        (χ₁ a : k) • (1 : Matrix ι ι k)) ∧
      (∀ a : M, ((π₂ (FactorSet.inl α a) : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) =
        (χ₂ a : k) • (1 : Matrix ι ι k)) := by
  obtain ⟨M, hMgrp, hMfin, α, hcenter, hcomm, -, hlift⟩ :=
    pgl_linearization_via_schur_representation_group k G
  obtain ⟨π₁, χ₁, hp₁, hk₁⟩ := hlift ι q₁
  obtain ⟨π₂, χ₂, hp₂, hk₂⟩ := hlift ι q₂
  exact ⟨M, hMgrp, hMfin, α, π₁, π₂, χ₁, χ₂, hcenter, hcomm, hp₁, hp₂, hk₁, hk₂⟩

/-- **Existence of a Lift on the Canonical Common Extension (§15.4):** Every projective action
`q : G →* PGL(ι, k)` of a finite group over an algebraically closed field `k` admits a linear lift
(not asserted to be canonical) over the canonical central extension
`(projectiveLiftingFactorSet k G).Extension`. -/
theorem pgl_linearization_via_common_extension
    (k G : Type) [Field k] [IsAlgClosed k] [Group G] [Finite G]
    (ι : Type) [Fintype ι] [DecidableEq ι] (q : G →* PGL(ι, k)) :
    (FactorSet.rightHom (projectiveLiftingFactorSet k G)).ker ≤
      Subgroup.center (projectiveLiftingFactorSet k G).Extension ∧
    ∃ π : (projectiveLiftingFactorSet k G).Extension →* Matrix.GeneralLinearGroup ι k,
      ∀ x : (projectiveLiftingFactorSet k G).Extension,
        Matrix.ProjGenLinGroup.mk (π x) =
          q (FactorSet.rightHom (projectiveLiftingFactorSet k G) x) := by
  refine ⟨projectiveLiftingFactorSet_ker_le_center k G, ?_⟩
  let b : Module.Basis ι k (ι → k) := Pi.basisFun k ι
  obtain ⟨ρ, β, hρ, htoPGL⟩ := MonoidHom.exists_isProjectiveRep_toPGL_eq q b
  obtain ⟨π₀, c, -, hπ₀⟩ := hρ.exists_commonExtension_linearization
  refine ⟨b.toGL.toMonoidHom.comp π₀, fun x => ?_⟩
  change Matrix.ProjGenLinGroup.mk (b.toGL (π₀ x)) =
    q (FactorSet.rightHom (projectiveLiftingFactorSet k G) x)
  rw [hπ₀ x, projGenLinGroup_mk_toGL_trans_smulOfUnit]
  rw [← IsProjectiveRep.toPGL_apply hρ b _, htoPGL]

/-- **Central Extension Fiber Product (§15.4):** Given three central extensions `Q, E₁, E₂ → G`
(surjective with central kernels), their fiber product `J ≤ Q × E₁ × E₂` surjects onto `G`, `Q`,
`E₁`, and `E₂`, and the kernel of `J → G` lies in `Subgroup.center J`. -/
theorem central_extension_fiber_product_projection
    {G Q E₁ E₂ : Type*} [Group G] [Group Q] [Group E₁] [Group E₂]
    (pQ : Q →* G) (p₁ : E₁ →* G) (p₂ : E₂ →* G)
    (hpQ : Function.Surjective pQ) (hp₁ : Function.Surjective p₁) (hp₂ : Function.Surjective p₂)
    (hcQ : pQ.ker ≤ Subgroup.center Q)
    (hc₁ : p₁.ker ≤ Subgroup.center E₁)
    (hc₂ : p₂.ker ≤ Subgroup.center E₂) :
    let J : Subgroup (Q × E₁ × E₂) :=
      { carrier := {x | pQ x.1 = p₁ x.2.1 ∧ pQ x.1 = p₂ x.2.2}
        one_mem' := by simp
        mul_mem' := fun {a b} ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
          ⟨by simp [ha1, hb1], by simp [ha2, hb2]⟩
        inv_mem' := fun {a} ⟨ha1, ha2⟩ =>
          ⟨by simp [ha1], by simp [ha2]⟩ }
    let pJ : J →* G := pQ.comp ((MonoidHom.fst Q (E₁ × E₂)).comp J.subtype)
    Function.Surjective pJ ∧
    pJ.ker ≤ Subgroup.center J ∧
    Function.Surjective ((MonoidHom.fst Q (E₁ × E₂)).comp J.subtype) ∧
    Function.Surjective (((MonoidHom.fst E₁ E₂).comp (MonoidHom.snd Q (E₁ × E₂))).comp J.subtype) ∧
    Function.Surjective (((MonoidHom.snd E₁ E₂).comp (MonoidHom.snd Q (E₁ × E₂))).comp J.subtype) := by
  intro J pJ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨q, hq⟩ := hpQ g
    obtain ⟨e₁, he₁⟩ := hp₁ g
    obtain ⟨e₂, he₂⟩ := hp₂ g
    exact ⟨⟨(q, e₁, e₂), ⟨hq.trans he₁.symm, hq.trans he₂.symm⟩⟩, hq⟩
  · intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    have hxQ : x.1.1 ∈ pQ.ker := hx
    have hx₁ : x.1.2.1 ∈ p₁.ker := by
      change p₁ x.1.2.1 = 1
      rw [← x.2.1]
      exact hx
    have hx₂ : x.1.2.2 ∈ p₂.ker := by
      change p₂ x.1.2.2 = 1
      rw [← x.2.2]
      exact hx
    apply Prod.ext
    · exact (Subgroup.mem_center_iff.mp (hcQ hxQ)) y.1.1
    · apply Prod.ext
      · exact (Subgroup.mem_center_iff.mp (hc₁ hx₁)) y.1.2.1
      · exact (Subgroup.mem_center_iff.mp (hc₂ hx₂)) y.1.2.2
  · intro q
    obtain ⟨e₁, he₁⟩ := hp₁ (pQ q)
    obtain ⟨e₂, he₂⟩ := hp₂ (pQ q)
    exact ⟨⟨(q, e₁, e₂), ⟨he₁.symm, he₂.symm⟩⟩, rfl⟩
  · intro e₁
    obtain ⟨q, hq⟩ := hpQ (p₁ e₁)
    obtain ⟨e₂, he₂⟩ := hp₂ (p₁ e₁)
    exact ⟨⟨(q, e₁, e₂), ⟨hq, hq.trans he₂.symm⟩⟩, rfl⟩
  · intro e₂
    obtain ⟨q, hq⟩ := hpQ (p₂ e₂)
    obtain ⟨e₁, he₁⟩ := hp₁ (p₂ e₂)
    exact ⟨⟨(q, e₁, e₂), ⟨hq.trans he₁.symm, hq⟩⟩, rfl⟩

/-- **Scalar Character Uniqueness of Projective Lifts (§15.4):** Any two linear representations
`π₁, π₂ : H →* GL(ι, k)` (`Nonempty ι`) inducing the same homomorphism to `PGL(ι, k)` differ by a
unique abstract homomorphism `η : H →* kˣ` (no topology or finiteness is asserted for general `H`). -/
theorem pgl_lift_scalar_uniqueness
    {H k ι : Type*} [Group H] [CommRing k] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (π₁ π₂ : H →* Matrix.GeneralLinearGroup ι k)
    (heq : ∀ h : H, Matrix.ProjGenLinGroup.mk (π₂ h) = Matrix.ProjGenLinGroup.mk (π₁ h)) :
    ∃! η : H →* kˣ,
      ∀ h : H, ((π₂ h : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) =
        (η h : k) • ((π₁ h : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) := by
  have hex : ∀ h : H, ∃ u : kˣ,
      ((π₂ h : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) =
        (u : k) • ((π₁ h : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) := by
    intro h
    obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp (heq h)
    refine ⟨u⁻¹, ?_⟩
    have hgl : π₂ h = π₁ h * Matrix.GeneralLinearGroup.scalar ι u⁻¹ := by
      rw [← hu, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    have hval := congrArg Units.val hgl
    have hsc : ((Matrix.GeneralLinearGroup.scalar ι u⁻¹ : Matrix.GeneralLinearGroup ι k) :
        Matrix ι ι k) = Matrix.diagonal (fun _ : ι => ((u⁻¹ : kˣ) : k)) := rfl
    change ((π₂ h : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) =
      ((π₁ h : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) *
        ((Matrix.GeneralLinearGroup.scalar ι u⁻¹ : Matrix.GeneralLinearGroup ι k) :
          Matrix ι ι k) at hval
    rw [hval, hsc]
    ext i j
    rw [Matrix.mul_diagonal]
    simp [smul_eq_mul, mul_comm]
  have huniq_val : ∀ (h : H) (u v : kˣ),
      ((π₂ h : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) =
        (u : k) • ((π₁ h : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) →
      ((π₂ h : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) =
        (v : k) • ((π₁ h : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) →
      u = v := by
    intro h u v hu hv
    have hsub : (u : k) • ((π₁ h : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) =
        (v : k) • ((π₁ h : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) := hu.symm.trans hv
    have hmul := congrArg
      (fun M : Matrix ι ι k => M * ((π₁ h)⁻¹ : Matrix.GeneralLinearGroup ι k).val) hsub
    simp only [Matrix.smul_mul] at hmul
    have hinv : ((π₁ h : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) *
        (((π₁ h)⁻¹ : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) =
        (1 : Matrix ι ι k) := by
      change (((π₁ h) * (π₁ h)⁻¹ : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) = 1
      simp
    rw [hinv] at hmul
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hent := congrFun (congrFun hmul i₀) i₀
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hent
    exact Units.ext hent
  choose f hf using hex
  let η : H →* kˣ :=
    { toFun := f
      map_one' := huniq_val 1 (f 1) 1 (hf 1) (by simp)
      map_mul' := fun a b => by
        apply huniq_val (a * b) (f (a * b)) (f a * f b) (hf (a * b))
        have h1 : ((π₂ (a * b) : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) =
            ((π₂ a : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) *
            ((π₂ b : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) := by
          rw [map_mul]; rfl
        have h2 : ((π₁ (a * b) : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) =
            ((π₁ a : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) *
            ((π₁ b : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k) := by
          rw [map_mul]; rfl
        rw [h1, hf a, hf b, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.val_mul] }
  refine ⟨η, hf, ?_⟩
  intro η' hη'
  ext h
  exact congrArg Units.val (huniq_val h (η' h) (η h) (hη' h) (hf h))

/-- **Finite Central Stem Extension for `A₅ → PGL(Fin 2, ℂ)` (§15.4–§15.5):** Finite central stem
extension linearizing every supplied `alternatingGroup (Fin 5) →* PGL(Fin 2, ℂ)` action (including
trivial `q`) to a `2`-dimensional linear representation with scalar central kernel character. Does
not construct the two faithful icosahedral actions, prove kernel order `2`, identify the cover with
`2.A₅`, or construct Tate Galois lifts. -/
theorem icosahedral_a5_stem_linearization :
    ∃ (M : Type) (_ : CommGroup M) (_ : Finite M)
      (α : FactorSet (alternatingGroup (Fin 5)) M),
      (FactorSet.rightHom α).ker ≤ Subgroup.center α.Extension ∧
      (FactorSet.rightHom α).ker ≤ commutator α.Extension ∧
      ∀ q : alternatingGroup (Fin 5) →* PGL(Fin 2, ℂ),
        ∃ (π : α.Extension →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (χ : M →* ℂˣ),
          (∀ x : α.Extension,
            Matrix.ProjGenLinGroup.mk (π x) = q (FactorSet.rightHom α x)) ∧
          (∀ a : M,
            ((π (FactorSet.inl α a) : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
              Matrix (Fin 2) (Fin 2) ℂ) =
              (χ a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨M, hMgrp, hMfin, α, hcenter, hcomm, -, hlift⟩ :=
    pgl_linearization_via_schur_representation_group ℂ (alternatingGroup (Fin 5))
  exact ⟨M, hMgrp, hMfin, α, hcenter, hcomm, fun q => hlift (Fin 2) q⟩

end UniformPotentialModularityTauCeti
