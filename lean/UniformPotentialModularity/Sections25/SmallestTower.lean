-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniformPotentialModularity.Core
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic

public section

/-!
# Wielandt Subnormal Join B_G(H) and Affine Step Subnormal Exclusion (§4.1, Eqs. 4.1–4.2)
-/

namespace UniformPotentialModularity

open scoped Pointwise

private lemma natCard_subgroup_lt_of_lt {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (h : A < B) : Nat.card A < Nat.card B := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_not_surjective (Subgroup.inclusion h.le)
    (Subgroup.inclusion_injective h.le) ?_
  intro hsurj
  apply h.ne
  refine le_antisymm h.le fun x hxB => ?_
  rcases hsurj ⟨x, hxB⟩ with ⟨a, ha⟩
  have : a.1 = x := congrArg Subtype.val ha
  exact this ▸ a.2

private lemma natCard_subgroup_lt_top {G : Type*} [Group G] [Finite G]
    {A : Subgroup G} (h : A < ⊤) : Nat.card A < Nat.card G := by
  have h1 := natCard_subgroup_lt_of_lt h
  have h2 : Nat.card (⊤ : Subgroup G) = Nat.card G :=
    Nat.card_congr Subgroup.topEquiv.toEquiv
  rwa [h2] at h1

private lemma isSubnormal_of_normal {G : Type*} [Group G] {H : Subgroup G} (h : H.Normal) :
    IsSubnormal H :=
  IsSubnormal.normal_of IsSubnormal.top le_top
    ⟨fun x hx g => h.conj_mem x.1 hx g.1⟩

private lemma isSubnormal_map_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {A : Subgroup G} (hA : IsSubnormal A) : IsSubnormal (A.map e.toMonoidHom) := by
  induction hA with
  | top =>
    rw [Subgroup.map_top_of_surjective _ e.surjective]
    exact IsSubnormal.top
  | @normal_of A K _ hAK hnorm ih =>
    refine IsSubnormal.normal_of ih (Subgroup.map_mono hAK) ?_
    refine ⟨fun x hx k => ?_⟩
    rcases hx with ⟨a, haA, haeq⟩
    rcases k.2 with ⟨g, hgK, hgeq⟩
    refine ⟨g * a * g⁻¹, hnorm.conj_mem ⟨a, hAK haA⟩ haA ⟨g, hgK⟩, ?_⟩
    have ha' : e a = x.1 := haeq
    have hg' : e g = k.1 := hgeq
    change e (g * a * g⁻¹) = k.1 * x.1 * k.1⁻¹
    rw [map_mul, map_mul, map_inv, hg', ha']

private lemma isSubnormal_inf_subgroupOf {G : Type*} [Group G] {A : Subgroup G}
    (hA : IsSubnormal A) (K : Subgroup G) : IsSubnormal (A.subgroupOf K) := by
  induction hA with
  | top =>
    have : (⊤ : Subgroup G).subgroupOf K = ⊤ := Subgroup.comap_top _
    rw [this]; exact IsSubnormal.top
  | @normal_of A M _ hAM hnorm ih =>
    refine IsSubnormal.normal_of ih (Subgroup.comap_mono hAM) ?_
    refine ⟨fun x hx m => ?_⟩
    exact hnorm.conj_mem ⟨(x.1 : G), hAM hx⟩ hx ⟨(m.1 : G), m.2⟩

private lemma isSubnormal_trans {G : Type*} [Group G] {A K : Subgroup G}
    (hAK : A ≤ K) (hA : IsSubnormal (A.subgroupOf K)) (hK : IsSubnormal K) :
    IsSubnormal A := by
  have haux : ∀ {B : Subgroup K}, IsSubnormal B → IsSubnormal (B.map K.subtype) := by
    intro B hB
    induction hB with
    | top =>
      rw [Subgroup.map_top, Subgroup.range_subtype]
      exact hK
    | @normal_of B M _ hBM hnorm ih =>
      refine IsSubnormal.normal_of ih (Subgroup.map_mono hBM) ?_
      refine ⟨fun x hx m => ?_⟩
      rcases hx with ⟨b, hbB, hbeq⟩
      rcases m.2 with ⟨u, huM, hueq⟩
      refine ⟨u * b * u⁻¹, hnorm.conj_mem ⟨b, hBM hbB⟩ hbB ⟨u, huM⟩, ?_⟩
      have hb' : (b.1 : G) = x.1 := hbeq
      have hu' : (u.1 : G) = m.1 := hueq
      change (u.1 : G) * b.1 * u.1⁻¹ = m.1 * x.1 * m.1⁻¹
      rw [hu', hb']
  have heq : (A.subgroupOf K).map K.subtype = A := Subgroup.map_subgroupOf_eq_of_le hAK
  rw [← heq]
  exact haux hA

private lemma isSubnormal_conj {G : Type*} [Group G] {A : Subgroup G}
    (hA : IsSubnormal A) (g : G) :
    IsSubnormal (A.map (MulAut.conj g).toMonoidHom) :=
  isSubnormal_map_equiv (MulAut.conj g) hA

private lemma isSubnormal_sup_of_normal_left {G : Type*} [Group G] {N B : Subgroup G}
    (hN : N.Normal) (hB : IsSubnormal B) : IsSubnormal (N ⊔ B) := by
  induction hB with
  | top =>
    rw [sup_top_eq]; exact IsSubnormal.top
  | @normal_of B K _ hBK hnorm ih =>
    refine IsSubnormal.normal_of ih (sup_le_sup_left hBK N) ?_
    refine ⟨fun x hx k => ?_⟩
    change k.1 * x.1 * k.1⁻¹ ∈ N ⊔ B
    have hk : k.1 ∈ (N : Set G) * (K : Set G) := by
      have : k.1 ∈ ((N ⊔ K : Subgroup G) : Set G) := k.2
      rwa [Subgroup.normal_mul N K] at this
    rcases hk with ⟨n₁, hn₁, k₁, hk₁, hkeq⟩
    have hx' : x.1 ∈ (N : Set G) * (B : Set G) := by
      have : x.1 ∈ ((N ⊔ B : Subgroup G) : Set G) := hx
      rwa [Subgroup.normal_mul N B] at this
    rcases hx' with ⟨n₂, hn₂, b₂, hb₂, hxeq⟩
    rw [← hkeq, ← hxeq]
    have h1 : k₁ * b₂ * k₁⁻¹ ∈ B := hnorm.conj_mem ⟨b₂, hBK hb₂⟩ hb₂ ⟨k₁, hk₁⟩
    have h2 : (n₁ * (k₁ * n₂ * k₁⁻¹) * (k₁ * b₂ * k₁⁻¹) * n₁⁻¹ * (k₁ * b₂ * k₁⁻¹)⁻¹) ∈ N := by
      have ha : k₁ * n₂ * k₁⁻¹ ∈ N := hN.conj_mem n₂ hn₂ k₁
      have hb : (k₁ * b₂ * k₁⁻¹) * n₁⁻¹ * (k₁ * b₂ * k₁⁻¹)⁻¹ ∈ N :=
        hN.conj_mem n₁⁻¹ (N.inv_mem hn₁) (k₁ * b₂ * k₁⁻¹)
      have hmul := N.mul_mem (N.mul_mem hn₁ ha) hb
      simpa [mul_assoc] using hmul
    have heq : (n₁ * k₁) * (n₂ * b₂) * (n₁ * k₁)⁻¹ =
        (n₁ * (k₁ * n₂ * k₁⁻¹) * (k₁ * b₂ * k₁⁻¹) * n₁⁻¹ * (k₁ * b₂ * k₁⁻¹)⁻¹) *
        (k₁ * b₂ * k₁⁻¹) := by group
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left h2) (Subgroup.mem_sup_right h1)

private lemma exists_proper_normal_of_subnormal_lt_top {G : Type*} [Group G] {A : Subgroup G}
    (hA : IsSubnormal A) (hlt : A < ⊤) :
    ∃ M : Subgroup G, M.Normal ∧ A ≤ M ∧ M < ⊤ := by
  induction hA with
  | top => exact absurd hlt (lt_irrefl _)
  | @normal_of A K hK hAK hnorm ih =>
    by_cases hKtop : K = ⊤
    · subst hKtop
      refine ⟨A, ⟨fun a ha g => ?_⟩, le_rfl, hlt⟩
      exact hnorm.conj_mem ⟨a, trivial⟩ ha ⟨g, trivial⟩
    · rcases ih (lt_of_le_of_ne le_top hKtop) with ⟨M, hMn, hKM, hMlt⟩
      exact ⟨M, hMn, le_trans hAK hKM, hMlt⟩

private lemma subgroupOf_sup_eq {G : Type*} [Group G] {A B L : Subgroup G}
    (hA : A ≤ L) (hB : B ≤ L) :
    (A.subgroupOf L) ⊔ (B.subgroupOf L) = (A ⊔ B).subgroupOf L := by
  apply le_antisymm
  · exact sup_le (Subgroup.comap_mono le_sup_left) (Subgroup.comap_mono le_sup_right)
  · intro x hx
    have hmap : (((A.subgroupOf L) ⊔ (B.subgroupOf L)).map L.subtype) = A ⊔ B := by
      rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hA,
          Subgroup.map_subgroupOf_eq_of_le hB]
    have hx' : x.1 ∈ ((A.subgroupOf L) ⊔ (B.subgroupOf L)).map L.subtype := hmap.symm ▸ hx
    rcases hx' with ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rwa [← this]

private lemma normalClosure_in_proper_normal {G : Type} [Group G] [Finite G]
    {A B M : Subgroup G} (hA : IsSubnormal A)
    (hBnorm : ∀ b ∈ B, A.map (MulAut.conj b).toMonoidHom = A)
    (hMnorm : M.Normal) (hAM : A ≤ M) (hAMne : A ≠ M) (hMB : M ⊔ B = ⊤) :
    ∃ A_cl : Subgroup G, A_cl.Normal ∧ A ≤ A_cl ∧ A_cl < M := by
  have hA_subM : IsSubnormal (A.subgroupOf M) := isSubnormal_inf_subgroupOf hA M
  have hA_ltM : A.subgroupOf M < ⊤ := by
    refine lt_of_le_of_ne le_top fun h => hAMne (le_antisymm hAM fun x hx => ?_)
    have hmem : (⟨x, hx⟩ : M) ∈ A.subgroupOf M := by rw [h]; exact Subgroup.mem_top _
    exact hmem
  rcases exists_proper_normal_of_subnormal_lt_top hA_subM hA_ltM with ⟨K₁, hK₁n, hAK₁, hK₁lt⟩
  let A_cl : Subgroup G := ⨆ x : M, A.map (MulAut.conj x.1).toMonoidHom
  have hA_le_cl : A ≤ A_cl := by
    have h1 : A = A.map (MulAut.conj (1 : M).1).toMonoidHom := by
      ext w; simp [Subgroup.mem_map]
    rw [h1]; exact le_iSup (fun x : M => A.map (MulAut.conj x.1).toMonoidHom) 1
  have hcl_le_K1 : A_cl ≤ K₁.map M.subtype := by
    refine iSup_le fun x => ?_
    rintro _ ⟨a, haA, rfl⟩
    exact ⟨x * ⟨a, hAM haA⟩ * x⁻¹, hK₁n.conj_mem _ (hAK₁ haA) x, rfl⟩
  have hcl_lt_M : A_cl < M :=
    lt_of_le_of_lt hcl_le_K1 (by
      refine lt_of_le_of_ne (Subgroup.map_subtype_le K₁) fun heq => ?_
      apply hK₁lt.ne
      rw [eq_top_iff]
      intro y _
      have hy : y.1 ∈ K₁.map M.subtype := heq.symm ▸ y.2
      rcases hy with ⟨z, hz, hzy⟩
      have : z = y := Subtype.ext hzy
      rwa [← this])
  have hcl_norm : A_cl.Normal := by
    have hconjM : ∀ y ∈ M, A_cl.map (MulAut.conj y).toMonoidHom ≤ A_cl := by
      intro y hy
      rw [Subgroup.map_iSup]
      refine iSup_le fun x => ?_
      have hcomp : (A.map (MulAut.conj x.1).toMonoidHom).map (MulAut.conj y).toMonoidHom =
          A.map (MulAut.conj ((⟨y, hy⟩ * x : M).1)).toMonoidHom := by
        ext w; simp [Subgroup.mem_map, mul_assoc]
      rw [hcomp]
      exact le_iSup (fun t : M => A.map (MulAut.conj t.1).toMonoidHom) (⟨y, hy⟩ * x)
    have hconjB : ∀ b ∈ B, A_cl.map (MulAut.conj b).toMonoidHom ≤ A_cl := by
      intro b hb
      rw [Subgroup.map_iSup]
      refine iSup_le fun x => ?_
      have hbx : b * x.1 * b⁻¹ ∈ M := hMnorm.conj_mem x.1 x.2 b
      have hcomp : (A.map (MulAut.conj x.1).toMonoidHom).map (MulAut.conj b).toMonoidHom =
          A.map (MulAut.conj (⟨b * x.1 * b⁻¹, hbx⟩ : M).1).toMonoidHom := by
        ext w
        constructor
        · rintro ⟨_, ⟨a, haA, rfl⟩, rfl⟩
          have hba : b * a * b⁻¹ ∈ A := by rw [← hBnorm b hb]; exact ⟨a, haA, rfl⟩
          refine ⟨b * a * b⁻¹, hba, ?_⟩
          change (b * x.1 * b⁻¹) * (b * a * b⁻¹) * (b * x.1 * b⁻¹)⁻¹ = b * (x.1 * a * x.1⁻¹) * b⁻¹
          group
        · rintro ⟨a, haA, rfl⟩
          have hba : b⁻¹ * a * (b⁻¹)⁻¹ ∈ A := by
            rw [← hBnorm b⁻¹ (B.inv_mem hb)]; exact ⟨a, haA, rfl⟩
          refine ⟨x.1 * (b⁻¹ * a * b) * x.1⁻¹, ⟨b⁻¹ * a * b, by simpa using hba, rfl⟩, ?_⟩
          change b * (x.1 * (b⁻¹ * a * b) * x.1⁻¹) * b⁻¹ = (b * x.1 * b⁻¹) * a * (b * x.1 * b⁻¹)⁻¹
          group
      rw [hcomp]
      exact le_iSup (fun t : M => A.map (MulAut.conj t.1).toMonoidHom) ⟨b * x.1 * b⁻¹, hbx⟩
    have hM_le : M ≤ Subgroup.normalizer (A_cl : Set G) := fun y hy => by
      rw [Subgroup.mem_normalizer_iff]
      intro z
      exact ⟨fun hz => hconjM y hy ⟨z, hz, rfl⟩,
             fun hz => by simpa [mul_assoc] using hconjM y⁻¹ (M.inv_mem hy) ⟨y * z * y⁻¹, hz, rfl⟩⟩
    have hB_le : B ≤ Subgroup.normalizer (A_cl : Set G) := fun b hb => by
      rw [Subgroup.mem_normalizer_iff]
      intro z
      exact ⟨fun hz => hconjB b hb ⟨z, hz, rfl⟩,
             fun hz => by simpa [mul_assoc] using hconjB b⁻¹ (B.inv_mem hb) ⟨b * z * b⁻¹, hz, rfl⟩⟩
    have htop : Subgroup.normalizer (A_cl : Set G) = ⊤ := by
      rw [eq_top_iff, ← hMB]; exact sup_le hM_le hB_le
    exact Subgroup.normalizer_eq_top_iff.mp htop
  exact ⟨A_cl, hcl_norm, hA_le_cl, hcl_lt_M⟩

/-- Wielandt's finite subnormal join theorem (§4.1): in any finite group `G`, the join of two
subnormal subgroups is subnormal. -/
private lemma isSubnormal_sup_finite :
    ∀ (n : ℕ) (G : Type) [Group G] [Finite G], Nat.card G ≤ n →
      ∀ A B : Subgroup G, IsSubnormal A → IsSubnormal B → IsSubnormal (A ⊔ B) := by
  intro n
  induction n with
  | zero =>
    intro G _ _ h0
    exact absurd (Nat.lt_of_lt_of_le Nat.card_pos h0) (Nat.not_lt_zero _)
  | succ n ihG =>
    intro G _ _ hGcard A B hA hB
    -- Helper 1: Join inside any proper subnormal subgroup `L < ⊤`.
    have hjoin_proper : ∀ {A' L : Subgroup G}, A' ≤ L → B ≤ L →
        IsSubnormal A' → IsSubnormal L → L < ⊤ → IsSubnormal (A' ⊔ B) := by
      intro A' L hAL hBL hA' hL hLlt
      have hLcard : Nat.card L ≤ n := by
        have := natCard_subgroup_lt_top hLlt; omega
      have hj := ihG L hLcard (A'.subgroupOf L) (B.subgroupOf L)
        (isSubnormal_inf_subgroupOf hA' L) (isSubnormal_inf_subgroupOf hB L)
      rw [subgroupOf_sup_eq hAL hBL] at hj
      exact isSubnormal_trans (sup_le hAL hBL) hj hL
    -- Helper 2: Finite join of subnormal subgroups of any proper subgroup `M < ⊤`.
    have hfin_join_proper : ∀ (M : Subgroup G), M < ⊤ →
        ∀ (S : Finset (Subgroup M)), (∀ X ∈ S, IsSubnormal X) → IsSubnormal (S.sup id) := by
      intro M hMlt S hS
      have hMcard : Nat.card M ≤ n := by
        have := natCard_subgroup_lt_top hMlt; omega
      classical
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sup_empty]
        exact isSubnormal_of_normal inferInstance
      | @insert X S hX ihS =>
        rw [Finset.sup_insert]
        exact ihG M hMcard X (S.sup id) (hS X (Finset.mem_insert_self X S))
          (ihS fun Y hY => hS Y (Finset.mem_insert_of_mem hY))
    -- Helper 3: If `B` normalizes `A`, induct on `Nat.card M` for normal `M ⊴ G`, `A ≤ M`.
    have hnorm_case : ∀ (m : ℕ) (A' : Subgroup G), IsSubnormal A' →
        (∀ b ∈ B, A'.map (MulAut.conj b).toMonoidHom = A') →
        ∀ (M : Subgroup G), M.Normal → A' ≤ M → Nat.card M ≤ m → IsSubnormal (A' ⊔ B) := by
      intro m
      induction m with
      | zero =>
        intro _ _ _ M _ _ hM0
        exact absurd (Nat.lt_of_lt_of_le Nat.card_pos hM0) (Nat.not_lt_zero _)
      | succ m ihM =>
        intro A' hA' hBnorm M hMnorm hAM hMcard
        by_cases hAMeq : A' = M
        · subst hAMeq; exact isSubnormal_sup_of_normal_left hMnorm hB
        · by_cases hMB : M ⊔ B = ⊤
          · rcases normalClosure_in_proper_normal hA' hBnorm hMnorm hAM hAMeq hMB with
              ⟨A_cl, hcl_norm, hA_le_cl, hcl_lt_M⟩
            have hcl_card : Nat.card A_cl ≤ m := by
              have := natCard_subgroup_lt_of_lt hcl_lt_M; omega
            exact ihM A' hA' hBnorm A_cl hcl_norm hA_le_cl hcl_card
          · exact hjoin_proper (le_trans hAM le_sup_left) le_sup_right hA'
              (isSubnormal_sup_of_normal_left hMnorm hB) (lt_of_le_of_ne le_top hMB)
    -- Downward induction on `Nat.card G - Nat.card A'`.
    have hdown : ∀ (d : ℕ) (A' : Subgroup G), IsSubnormal A' → Nat.card G - Nat.card A' ≤ d →
        IsSubnormal (A' ⊔ B) := by
      intro d
      induction d with
      | zero =>
        intro A' hA' hd
        have hAtop : A' = ⊤ := by
          by_contra hne
          have hlt := natCard_subgroup_lt_top (lt_of_le_of_ne le_top hne)
          omega
        rw [hAtop, top_sup_eq]; exact IsSubnormal.top
      | succ d ihd =>
        intro A' hA' hd
        by_cases hAtop : A' = ⊤
        · rw [hAtop, top_sup_eq]; exact IsSubnormal.top
        · rcases exists_proper_normal_of_subnormal_lt_top hA' (lt_of_le_of_ne le_top hAtop) with
            ⟨M, hMnorm, hAM, hMlt⟩
          by_cases hMB : M ⊔ B = ⊤
          · let J := A' ⊔ B
            let _ := Fintype.ofFinite J
            let A_J : Subgroup G := ⨆ g : J, A'.map (MulAut.conj g.1).toMonoidHom
            have hAJ_le_M : A_J ≤ M := by
              refine iSup_le fun g => ?_
              rintro _ ⟨a, haA, rfl⟩
              exact hMnorm.conj_mem a (hAM haA) g.1
            have hAJ_le_J : A_J ≤ J := by
              refine iSup_le fun g => ?_
              rintro _ ⟨a, haA, rfl⟩
              exact J.mul_mem (J.mul_mem g.2 (Subgroup.mem_sup_left haA)) (J.inv_mem g.2)
            have hA_le_AJ : A' ≤ A_J := by
              have h1 : A' = A'.map (MulAut.conj (1 : J).1).toMonoidHom := by
                ext w; simp [Subgroup.mem_map]
              rw [h1]; exact le_iSup (fun g : J => A'.map (MulAut.conj g.1).toMonoidHom) 1
            have hAJ_sub : IsSubnormal A_J := by
              classical
              let S : Finset (Subgroup M) :=
                Finset.univ.image (fun g : J => (A'.map (MulAut.conj g.1).toMonoidHom).subgroupOf M)
              have hSsub : ∀ X ∈ S, IsSubnormal X := by
                intro X hX
                rcases Finset.mem_image.mp hX with ⟨g, _, rfl⟩
                exact isSubnormal_inf_subgroupOf (isSubnormal_conj hA' g.1) M
              have hsup_sub : IsSubnormal (S.sup id) := hfin_join_proper M hMlt S hSsub
              have hsup_eq : S.sup id = A_J.subgroupOf M := by
                apply le_antisymm
                · refine Finset.sup_le fun X hX => ?_
                  rcases Finset.mem_image.mp hX with ⟨g, _, rfl⟩
                  exact Subgroup.comap_mono
                    (le_iSup (fun t : J => A'.map (MulAut.conj t.1).toMonoidHom) g)
                · have hmap_eq : (S.sup id).map M.subtype = A_J := by
                    apply le_antisymm
                    · rw [Subgroup.map_le_iff_le_comap]
                      refine Finset.sup_le fun X hX => ?_
                      rcases Finset.mem_image.mp hX with ⟨g, _, rfl⟩
                      exact Subgroup.comap_mono
                        (le_iSup (fun t : J => A'.map (MulAut.conj t.1).toMonoidHom) g)
                    · refine iSup_le fun g => ?_
                      have hle : A'.map (MulAut.conj g.1).toMonoidHom ≤ M := by
                        rintro _ ⟨a, haA, rfl⟩; exact hMnorm.conj_mem a (hAM haA) g.1
                      rw [← Subgroup.map_subgroupOf_eq_of_le hle]
                      exact Subgroup.map_mono
                        (Finset.le_sup (f := id)
                          (Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩))
                  intro x hx
                  have hx' : x.1 ∈ (S.sup id).map M.subtype := hmap_eq.symm ▸ hx
                  rcases hx' with ⟨y, hy, hyx⟩
                  have : y = x := Subtype.ext hyx
                  rwa [← this]
              rw [hsup_eq] at hsup_sub
              exact isSubnormal_trans hAJ_le_M hsup_sub (isSubnormal_of_normal hMnorm)
            by_cases hAeq : A' = A_J
            · have hBnorm : ∀ b ∈ B, A'.map (MulAut.conj b).toMonoidHom = A' := by
                intro b hb
                apply le_antisymm
                · nth_rw 2 [hAeq]
                  exact le_iSup (fun g : J => A'.map (MulAut.conj g.1).toMonoidHom)
                    ⟨b, Subgroup.mem_sup_right hb⟩
                · intro a haA
                  have h1 : b⁻¹ * a * (b⁻¹)⁻¹ ∈ A' := by
                    have hle : A'.map (MulAut.conj b⁻¹).toMonoidHom ≤ A' := by
                      nth_rw 2 [hAeq]
                      exact le_iSup (fun g : J => A'.map (MulAut.conj g.1).toMonoidHom)
                        ⟨b⁻¹, Subgroup.mem_sup_right (B.inv_mem hb)⟩
                    exact hle ⟨a, haA, rfl⟩
                  refine ⟨b⁻¹ * a * b, by simpa using h1, ?_⟩
                  change b * (b⁻¹ * a * b) * b⁻¹ = a
                  group
              exact hnorm_case (Nat.card M) A' hA' hBnorm M hMnorm hAM le_rfl
            · have hJeq : A_J ⊔ B = A' ⊔ B :=
                le_antisymm (sup_le hAJ_le_J le_sup_right) (sup_le_sup_right hA_le_AJ B)
              rw [← hJeq]
              have hlt_card := natCard_subgroup_lt_of_lt (lt_of_le_of_ne hA_le_AJ hAeq)
              exact ihd A_J hAJ_sub (by omega)
          · exact hjoin_proper (le_trans hAM le_sup_left) le_sup_right hA'
              (isSubnormal_sup_of_normal_left hMnorm hB) (lt_of_le_of_ne le_top hMB)
    exact hdown (Nat.card G - Nat.card A) A hA le_rfl

private lemma isSubnormal_finset_sup {G : Type} [Group G] [Finite G]
    (s : Finset (Subgroup G)) (hs : ∀ X ∈ s, IsSubnormal X) :
    IsSubnormal (s.sup id) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact isSubnormal_of_normal inferInstance
  | @insert X s hX ih =>
    rw [Finset.sup_insert]
    exact isSubnormal_sup_finite (Nat.card G) G le_rfl X (s.sup id)
      (hs X (Finset.mem_insert_self X s))
      (ih fun Y hY => hs Y (Finset.mem_insert_of_mem hY))

private lemma exists_largest_subnormal {G : Type} [Group G] [Finite G] (H : Subgroup G) :
    ∃ B : Subgroup G, B ≤ H ∧ IsSubnormal B ∧
      (∀ K : Subgroup G, K ≤ H → IsSubnormal K → K ≤ B) ∧
      (B.subgroupOf H).Normal := by
  classical
  let _ := Fintype.ofFinite G
  let subs : Finset (Subgroup G) :=
    Finset.univ.filter (fun X : Subgroup G => X ≤ H ∧ IsSubnormal X)
  let B : Subgroup G := subs.sup id
  have hBH : B ≤ H := Finset.sup_le fun X hX => (Finset.mem_filter.mp hX).2.1
  have hBsub : IsSubnormal B :=
    isSubnormal_finset_sup subs fun X hX => (Finset.mem_filter.mp hX).2.2
  have hBmax : ∀ K : Subgroup G, K ≤ H → IsSubnormal K → K ≤ B := fun K hKH hKsub =>
    Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ K, hKH, hKsub⟩)
  have hBnorm : (B.subgroupOf H).Normal := by
    refine ⟨fun x hx h => ?_⟩
    change h.1 * x.1 * h.1⁻¹ ∈ B
    have hconj_le : B.map (MulAut.conj h.1).toMonoidHom ≤ H := by
      rintro _ ⟨b, hbB, rfl⟩
      exact H.mul_mem (H.mul_mem h.2 (hBH hbB)) (H.inv_mem h.2)
    exact hBmax _ hconj_le (isSubnormal_conj hBsub h.1) ⟨x.1, hx, rfl⟩
  exact ⟨B, hBH, hBsub, hBmax, hBnorm⟩

/-- §4.1 (Eq. 4.2): Any subnormal subgroup `K ≤ J` in a faithful irreducible elementary abelian
affine group `V ⋊ J` is trivial. -/
private lemma subnormal_in_affine_complement_eq_bot {G : Type} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (V J : Subgroup G)
    (hVnorm : V.Normal) (_hVp : IsPGroup p V) (_hVcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x)
    (hinf : V ⊓ J = ⊥) (_hsup : V ⊔ J = ⊤)
    (hirred : ∀ W : Subgroup G, W ≤ V → (∀ j ∈ J, ∀ w ∈ W, j * w * j⁻¹ ∈ W) → W = ⊥ ∨ W = V)
    (hfaith : ∀ j ∈ J, (∀ v ∈ V, j * v * j⁻¹ = v) → j = 1)
    (K : Subgroup G) (hKJ : K ≤ J) (hKsub : IsSubnormal K) : K = ⊥ := by
  rcases exists_largest_subnormal J with ⟨B, hBJ, hBsub, hBmax, hBnormJ⟩
  have hBnormJ' : ∀ j ∈ J, ∀ b ∈ B, j * b * j⁻¹ ∈ B := fun j hj b hb =>
    hBnormJ.conj_mem ⟨b, hBJ hb⟩ hb ⟨j, hj⟩
  have hBbot : B = ⊥ := by
    by_cases hVbot : V = ⊥
    · rw [eq_bot_iff]
      intro b hb
      rw [Subgroup.mem_bot]
      refine hfaith b (hBJ hb) fun v hv => ?_
      rw [hVbot, Subgroup.mem_bot] at hv
      subst hv; simp
    · have hex_cent : ∀ {X : Subgroup G}, IsSubnormal X → V ⊓ X = ⊥ →
          ∃ v ∈ V, v ≠ 1 ∧ ∀ x ∈ X, x * v * x⁻¹ = v := by
        intro X hX
        induction hX with
        | top =>
          intro hinf'
          rw [inf_top_eq] at hinf'
          exact absurd hinf' hVbot
        | @normal_of X Y hY hXY hXnormY ih =>
          intro hVX
          by_cases hVY : V ⊓ Y = ⊥
          · rcases ih hVY with ⟨v, hvV, hv1, hvY⟩
            exact ⟨v, hvV, hv1, fun x hx => hvY x (hXY hx)⟩
          · have hex : ∃ v ∈ V ⊓ Y, v ≠ 1 := by
              by_contra h
              push Not at h
              apply hVY
              rw [eq_bot_iff]
              exact fun v hv => Subgroup.mem_bot.mpr (h v hv)
            rcases hex with ⟨v, ⟨hvV, hvY⟩, hv1⟩
            refine ⟨v, hvV, hv1, fun x hxX => ?_⟩
            have hxY : x ∈ Y := hXY hxX
            have hcomm_in_X : x * v * x⁻¹ * v⁻¹ ∈ X := by
              have h1 : v * x⁻¹ * v⁻¹ ∈ X :=
                hXnormY.conj_mem ⟨x⁻¹, Y.inv_mem hxY⟩ (X.inv_mem hxX) ⟨v, hvY⟩
              have h2 := X.mul_mem hxX h1
              simpa [mul_assoc] using h2
            have hcomm_in_V : x * v * x⁻¹ * v⁻¹ ∈ V :=
              V.mul_mem (hVnorm.conj_mem v hvV x) (V.inv_mem hvV)
            have h1 : x * v * x⁻¹ * v⁻¹ = 1 :=
              Subgroup.mem_bot.mp (hVX ▸ ⟨hcomm_in_V, hcomm_in_X⟩)
            exact mul_inv_eq_one.mp h1
      have hVB : V ⊓ B = ⊥ := eq_bot_iff.mpr (hinf ▸ inf_le_inf_left V hBJ)
      rcases hex_cent hBsub hVB with ⟨v₀, hv₀V, hv₀1, hv₀cent⟩
      let W : Subgroup G :=
        { carrier := { v | v ∈ V ∧ ∀ b ∈ B, b * v * b⁻¹ = v }
          one_mem' := ⟨V.one_mem, fun _ _ => by simp⟩
          mul_mem' := by
            rintro u w ⟨huV, huB⟩ ⟨hwV, hwB⟩
            refine ⟨V.mul_mem huV hwV, fun b hb => ?_⟩
            calc b * (u * w) * b⁻¹ = (b * u * b⁻¹) * (b * w * b⁻¹) := by group
              _ = u * w := by rw [huB b hb, hwB b hb]
          inv_mem' := by
            rintro u ⟨huV, huB⟩
            refine ⟨V.inv_mem huV, fun b hb => ?_⟩
            calc b * u⁻¹ * b⁻¹ = (b * u * b⁻¹)⁻¹ := by group
              _ = u⁻¹ := by rw [huB b hb] }
      have hW_le_V : W ≤ V := fun _ h => h.1
      have hW_inv : ∀ j ∈ J, ∀ w ∈ W, j * w * j⁻¹ ∈ W := by
        intro j hj w ⟨hwV, hwB⟩
        refine ⟨hVnorm.conj_mem w hwV j, fun b hb => ?_⟩
        have hjb : j⁻¹ * b * j ∈ B := by
          simpa using hBnormJ' j⁻¹ (J.inv_mem hj) b hb
        have h1 := hwB (j⁻¹ * b * j) hjb
        calc b * (j * w * j⁻¹) * b⁻¹ = j * ((j⁻¹ * b * j) * w * (j⁻¹ * b * j)⁻¹) * j⁻¹ := by group
          _ = j * w * j⁻¹ := by rw [h1]
      have hW_ne_bot : W ≠ ⊥ := by
        intro hbot
        exact hv₀1 (Subgroup.mem_bot.mp (hbot ▸ ⟨hv₀V, hv₀cent⟩))
      have hW_eq_V : W = V := (hirred W hW_le_V hW_inv).resolve_left hW_ne_bot
      rw [eq_bot_iff]
      intro b hb
      rw [Subgroup.mem_bot]
      refine hfaith b (hBJ hb) fun v hv => ?_
      have hvW : v ∈ W := hW_eq_V.symm ▸ hv
      exact hvW.2 b hb
  exact eq_bot_iff.mpr (hBbot ▸ hBmax K hKJ hKsub)

/-- §4.1 (Eqs. 4.1–4.2): existence and uniqueness of the largest subnormal subgroup `B_G(H) ⊴ H`
in any finite group (Wielandt subnormal join), normality of `A ⊓ S` in `A ⊔ S` for abelian normal
`A`, and vanishing of subnormal subgroups inside the point stabilizer `J` of a faithful irreducible
elementary abelian affine step `V ⋊ J`. -/
theorem thm_4_1_subnormal_join_and_affine_chain :
    (∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
      ∃ B : Subgroup G, B ≤ H ∧ IsSubnormal B ∧
        (∀ K : Subgroup G, K ≤ H → IsSubnormal K → K ≤ B) ∧
        (B.subgroupOf H).Normal) ∧
    (∀ (G : Type) [Group G] (A S : Subgroup G),
      A.Normal → (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) →
      ((A ⊓ S).subgroupOf (A ⊔ S)).Normal) ∧
    (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (V J : Subgroup G),
      V.Normal → IsPGroup p V → (∀ x ∈ V, ∀ y ∈ V, x * y = y * x) →
      V ⊓ J = ⊥ → V ⊔ J = ⊤ →
      (∀ W : Subgroup G, W ≤ V → (∀ j ∈ J, ∀ w ∈ W, j * w * j⁻¹ ∈ W) → W = ⊥ ∨ W = V) →
      (∀ j ∈ J, (∀ v ∈ V, j * v * j⁻¹ = v) → j = 1) →
      ∀ K : Subgroup G, K ≤ J → IsSubnormal K → K = ⊥) := by
  refine ⟨fun _ _ _ H => exists_largest_subnormal H, ?_,
    fun _ _ _ p _ V J hVn hVp hVc hinf hsup hirr hfaith K hKJ hKs =>
      subnormal_in_affine_complement_eq_bot p V J hVn hVp hVc hinf hsup hirr hfaith K hKJ hKs⟩
  · intro G _ A S hAnorm hAcomm
    refine ⟨fun x hx g => ?_⟩
    change g.1 * x.1 * g.1⁻¹ ∈ A ⊓ S
    have hg : g.1 ∈ (A : Set G) * (S : Set G) := by
      have : g.1 ∈ ((A ⊔ S : Subgroup G) : Set G) := g.2
      rwa [Subgroup.normal_mul A S] at this
    rcases hg with ⟨a, haA, s, hsS, hgeq⟩
    rw [← hgeq]
    have hxA : x.1 ∈ A := hx.1
    have hxS : x.1 ∈ S := hx.2
    have hsxA : s * x.1 * s⁻¹ ∈ A := hAnorm.conj_mem x.1 hxA s
    have hconj : (a * s) * x.1 * (a * s)⁻¹ = s * x.1 * s⁻¹ := by
      calc (a * s) * x.1 * (a * s)⁻¹ = a * (s * x.1 * s⁻¹) * a⁻¹ := by group
        _ = (s * x.1 * s⁻¹) * a * a⁻¹ := by rw [hAcomm a haA _ hsxA]
        _ = s * x.1 * s⁻¹ := by group
    rw [hconj]
    exact ⟨hsxA, S.mul_mem (S.mul_mem hsS hxS) (S.inv_mem hsS)⟩

end UniformPotentialModularity
