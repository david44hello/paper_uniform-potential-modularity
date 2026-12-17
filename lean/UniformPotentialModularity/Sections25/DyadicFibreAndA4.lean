-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniformPotentialModularity.Core
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

public section

/-!
# Dyadic Cyclic-Inertia Commutator Cosets and A₄ = V ⋊ H Structure (§5.1, §5.5)
-/

namespace UniformPotentialModularity

private lemma dyadic_commutator_fibre {H : Type} [Group H] (I : Subgroup H)
    (hInorm : I.Normal) (hIcyc : IsCyclic I) (h₀ : H) (hgen : I ⊔ Subgroup.zpowers h₀ = ⊤) :
    (∀ g : H, g ∈ commutator H ↔ ∃ a ∈ I, g = a * h₀ * a⁻¹ * h₀⁻¹) ∧
    (∀ x : H, (∃ g ∈ commutator H, x = h₀ * g) ↔ ∃ a ∈ I, x = a * h₀ * a⁻¹) := by
  have hIcomm : ∀ x ∈ I, ∀ y ∈ I, x * y = y * x := by
    intro x hx y hy
    let _ : CommGroup I := IsCyclic.commGroup
    exact congrArg Subtype.val (mul_comm (⟨x, hx⟩ : I) ⟨y, hy⟩)
  have hconj_mem : ∀ a ∈ I, a * h₀ * a⁻¹ * h₀⁻¹ ∈ I := by
    intro a ha
    have h1 : h₀ * a⁻¹ * h₀⁻¹ ∈ I := hInorm.conj_mem a⁻¹ (I.inv_mem ha) h₀
    have h2 : a * (h₀ * a⁻¹ * h₀⁻¹) ∈ I := I.mul_mem ha h1
    simpa [mul_assoc] using h2
  let φ : I →* H :=
    { toFun := fun a => a.1 * h₀ * a.1⁻¹ * h₀⁻¹
      map_one' := by simp
      map_mul' := fun a b => by
        have hb : b.1 * h₀ * b.1⁻¹ * h₀⁻¹ ∈ I := hconj_mem b.1 b.2
        have hc : a.1 * (b.1 * h₀ * b.1⁻¹ * h₀⁻¹) = (b.1 * h₀ * b.1⁻¹ * h₀⁻¹) * a.1 :=
          hIcomm a.1 a.2 _ hb
        have hc2 : (a.1 * (b.1 * h₀ * b.1⁻¹ * h₀⁻¹)) * a.1⁻¹ = b.1 * h₀ * b.1⁻¹ * h₀⁻¹ := by
          rw [hc]; group
        calc (a * b).1 * h₀ * (a * b).1⁻¹ * h₀⁻¹
            = (a.1 * (b.1 * h₀ * b.1⁻¹ * h₀⁻¹) * a.1⁻¹) * (a.1 * h₀ * a.1⁻¹ * h₀⁻¹) := by
                change (a.1 * b.1) * h₀ * (a.1 * b.1)⁻¹ * h₀⁻¹ = _
                group
          _ = (b.1 * h₀ * b.1⁻¹ * h₀⁻¹) * (a.1 * h₀ * a.1⁻¹ * h₀⁻¹) := by rw [hc2]
          _ = (a.1 * h₀ * a.1⁻¹ * h₀⁻¹) * (b.1 * h₀ * b.1⁻¹ * h₀⁻¹) :=
                hIcomm _ hb _ (hconj_mem a.1 a.2) }
  let K : Subgroup H := φ.range
  have hK_le_I : K ≤ I := by
    rintro g ⟨a, rfl⟩
    exact hconj_mem a.1 a.2
  have hK_le_comm : K ≤ commutator H := by
    rintro g ⟨a, rfl⟩
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a.1) (Subgroup.mem_top h₀)
  have hK_norm : K.Normal := by
    have hI_le : I ≤ Subgroup.normalizer (K : Set H) := by
      intro x hx
      rw [Subgroup.mem_normalizer_iff]
      intro k
      constructor
      · intro hk
        have : x * k * x⁻¹ = k := by
          rw [hIcomm x hx k (hK_le_I hk)]; group
        rwa [this]
      · intro hk
        have hxkx : x * k * x⁻¹ ∈ I := hK_le_I hk
        have hkI : k ∈ I := by
          have := I.mul_mem (I.inv_mem hx) (I.mul_mem hxkx hx)
          simpa [mul_assoc] using this
        have : x * k * x⁻¹ = k := by rw [hIcomm x hx k hkI]; group
        rwa [← this]
    have hh0_mem : h₀ ∈ Subgroup.normalizer (K : Set H) := by
      rw [Subgroup.mem_normalizer_iff]
      intro k
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨⟨h₀ * a.1 * h₀⁻¹, hInorm.conj_mem a.1 a.2 h₀⟩, ?_⟩
        change (h₀ * a.1 * h₀⁻¹) * h₀ * (h₀ * a.1 * h₀⁻¹)⁻¹ * h₀⁻¹ =
          h₀ * (a.1 * h₀ * a.1⁻¹ * h₀⁻¹) * h₀⁻¹
        group
      · rintro ⟨a, ha⟩
        refine ⟨⟨h₀⁻¹ * a.1 * h₀, by simpa using hInorm.conj_mem a.1 a.2 h₀⁻¹⟩, ?_⟩
        have h1 : k = h₀⁻¹ * (h₀ * k * h₀⁻¹) * h₀ := by group
        rw [h1, ← ha]
        change (h₀⁻¹ * a.1 * h₀) * h₀ * (h₀⁻¹ * a.1 * h₀)⁻¹ * h₀⁻¹ =
          h₀⁻¹ * (a.1 * h₀ * a.1⁻¹ * h₀⁻¹) * h₀
        group
    have hnorm_top : Subgroup.normalizer (K : Set H) = ⊤ := by
      rw [eq_top_iff, ← hgen]
      exact sup_le hI_le (Subgroup.zpowers_le.mpr hh0_mem)
    exact Subgroup.normalizer_eq_top_iff.mp hnorm_top
  have hcomm_le_K : commutator H ≤ K := by
    have : K.Normal := hK_norm
    have hqcomm : ∀ x y : H ⧸ K, x * y = y * x := by
      -- Elements of H whose image in H ⧸ K is central form a subgroup containing I and h₀.
      have hcenter_I : ∀ a ∈ I, (QuotientGroup.mk a : H ⧸ K) ∈ Subgroup.center (H ⧸ K) := by
        intro a ha
        rw [Subgroup.mem_center_iff]
        intro q
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
        -- Subgroup of y ∈ H commuting with a mod K contains I and h₀.
        let C : Subgroup H :=
          { carrier := { y | (QuotientGroup.mk y : H ⧸ K) * QuotientGroup.mk a =
              QuotientGroup.mk a * QuotientGroup.mk y }
            one_mem' := by simp
            mul_mem' := by
              intro u v hu hv
              change QuotientGroup.mk (u * v) * _ = _
              rw [QuotientGroup.mk_mul, mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
            inv_mem' := by
              intro u hu
              change QuotientGroup.mk u⁻¹ * _ = _
              rw [QuotientGroup.mk_inv]
              calc (QuotientGroup.mk u)⁻¹ * QuotientGroup.mk a
                  = (QuotientGroup.mk u)⁻¹ * (QuotientGroup.mk a * QuotientGroup.mk u) *
                      (QuotientGroup.mk u)⁻¹ := by group
                _ = (QuotientGroup.mk u)⁻¹ * (QuotientGroup.mk u * QuotientGroup.mk a) *
                      (QuotientGroup.mk u)⁻¹ := by rw [hu]
                _ = QuotientGroup.mk a * (QuotientGroup.mk u)⁻¹ := by group }
        have hIC : I ≤ C := fun u hu => by
          change QuotientGroup.mk u * QuotientGroup.mk a = QuotientGroup.mk a * QuotientGroup.mk u
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hIcomm u hu a ha]
        have hh0C : h₀ ∈ C := by
          change QuotientGroup.mk h₀ * QuotientGroup.mk a = QuotientGroup.mk a * QuotientGroup.mk h₀
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
          have hmem2 : a⁻¹ * h₀ * a * h₀⁻¹ ∈ K := by
            refine ⟨⟨a⁻¹, I.inv_mem ha⟩, ?_⟩
            change a⁻¹ * h₀ * (a⁻¹)⁻¹ * h₀⁻¹ = a⁻¹ * h₀ * a * h₀⁻¹
            rw [inv_inv]
          have hmem3 : h₀⁻¹ * (a⁻¹ * h₀ * a * h₀⁻¹) * h₀ ∈ K := by
            simpa using hK_norm.conj_mem _ hmem2 h₀⁻¹
          have heq : (h₀ * a)⁻¹ * (a * h₀) = (h₀⁻¹ * (a⁻¹ * h₀ * a * h₀⁻¹) * h₀)⁻¹ := by group
          rw [heq]
          exact K.inv_mem hmem3
        have hCtop : C = ⊤ := by
          rw [eq_top_iff, ← hgen]
          exact sup_le hIC (Subgroup.zpowers_le.mpr hh0C)
        have hy : y ∈ C := by rw [hCtop]; exact Subgroup.mem_top y
        exact hy
      have hcenter_h0 : (QuotientGroup.mk h₀ : H ⧸ K) ∈ Subgroup.center (H ⧸ K) := by
        rw [Subgroup.mem_center_iff]
        intro q
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
        let C : Subgroup H :=
          { carrier := { y | (QuotientGroup.mk y : H ⧸ K) * QuotientGroup.mk h₀ =
              QuotientGroup.mk h₀ * QuotientGroup.mk y }
            one_mem' := by simp
            mul_mem' := by
              intro u v hu hv
              change QuotientGroup.mk (u * v) * _ = _
              rw [QuotientGroup.mk_mul, mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
            inv_mem' := by
              intro u hu
              change QuotientGroup.mk u⁻¹ * _ = _
              rw [QuotientGroup.mk_inv]
              calc (QuotientGroup.mk u)⁻¹ * QuotientGroup.mk h₀
                  = (QuotientGroup.mk u)⁻¹ * (QuotientGroup.mk h₀ * QuotientGroup.mk u) *
                      (QuotientGroup.mk u)⁻¹ := by group
                _ = (QuotientGroup.mk u)⁻¹ * (QuotientGroup.mk u * QuotientGroup.mk h₀) *
                      (QuotientGroup.mk u)⁻¹ := by rw [hu]
                _ = QuotientGroup.mk h₀ * (QuotientGroup.mk u)⁻¹ := by group }
        have hIC : I ≤ C := fun a ha => (Subgroup.mem_center_iff.mp (hcenter_I a ha) _).symm
        have hh0C : h₀ ∈ C := rfl
        have hCtop : C = ⊤ := by
          rw [eq_top_iff, ← hgen]
          exact sup_le hIC (Subgroup.zpowers_le.mpr hh0C)
        have hy : y ∈ C := by rw [hCtop]; exact Subgroup.mem_top y
        exact hy
      have hctop : (Subgroup.center (H ⧸ K)).comap (QuotientGroup.mk' K) = ⊤ := by
        rw [eq_top_iff, ← hgen]
        exact sup_le (fun a ha => hcenter_I a ha) (Subgroup.zpowers_le.mpr hcenter_h0)
      intro x y
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
      have hu : (QuotientGroup.mk u : H ⧸ K) ∈ Subgroup.center (H ⧸ K) := by
        have hmem : u ∈ (Subgroup.center (H ⧸ K)).comap (QuotientGroup.mk' K) := by
          rw [hctop]; exact Subgroup.mem_top u
        exact hmem
      exact (Subgroup.mem_center_iff.mp hu y).symm
    let _ : CommGroup (H ⧸ K) := { mul_comm := hqcomm }
    rw [← QuotientGroup.ker_mk' K]
    exact Abelianization.commutator_subset_ker (QuotientGroup.mk' K)
  have hcomm_eq : commutator H = K := le_antisymm hcomm_le_K hK_le_comm
  refine ⟨?_, ?_⟩
  · intro g
    rw [hcomm_eq]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a.1, a.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
  · intro x
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hg' : h₀ * g * h₀⁻¹ ∈ K := by
        rw [hcomm_eq] at hg
        exact hK_norm.conj_mem g hg h₀
      rcases hg' with ⟨a, ha⟩
      refine ⟨a.1, a.2, ?_⟩
      have h1 : a.1 * h₀ * a.1⁻¹ * h₀⁻¹ = h₀ * g * h₀⁻¹ := ha
      calc h₀ * g = (h₀ * g * h₀⁻¹) * h₀ := by group
        _ = (a.1 * h₀ * a.1⁻¹ * h₀⁻¹) * h₀ := by rw [← h1]
        _ = a.1 * h₀ * a.1⁻¹ := by group
    · rintro ⟨a, ha, rfl⟩
      have hk : a * h₀ * a⁻¹ * h₀⁻¹ ∈ K := ⟨⟨a, ha⟩, rfl⟩
      have hg : h₀⁻¹ * (a * h₀ * a⁻¹ * h₀⁻¹) * h₀ ∈ commutator H := by
        rw [hcomm_eq]
        simpa using hK_norm.conj_mem _ hk h₀⁻¹
      refine ⟨h₀⁻¹ * (a * h₀ * a⁻¹ * h₀⁻¹) * h₀, hg, ?_⟩
      group

private lemma a4_semidirect_structure :
    ∃ V H : Subgroup (alternatingGroup (Fin 4)),
      V.Normal ∧ Nat.card V = 4 ∧ (∀ x ∈ V, x ^ 2 = 1) ∧
      Nat.card H = 3 ∧ V ⊓ H = ⊥ ∧ V ⊔ H = ⊤ ∧
      (∀ x ∈ V, x ≠ 1 → ∀ y ∈ V, y ≠ 1 → ∃ h ∈ H, h * x * h⁻¹ = y) ∧
      Nat.card (alternatingGroup (Fin 4)) = 12 := by
  let v₁ : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let v₂ : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let v₃ : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let c : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let V : Subgroup (alternatingGroup (Fin 4)) :=
    { carrier := {x | x = 1 ∨ x = v₁ ∨ x = v₂ ∨ x = v₃}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro x y hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
      inv_mem' := by
        intro x hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide }
  let H : Subgroup (alternatingGroup (Fin 4)) :=
    { carrier := {x | x = 1 ∨ x = c ∨ x = c * c}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro x y hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
      inv_mem' := by
        intro x hx
        rcases hx with rfl | rfl | rfl <;> decide }
  have hV_norm : V.Normal := by
    refine ⟨fun x hx g => ?_⟩
    change g * x * g⁻¹ = 1 ∨ g * x * g⁻¹ = v₁ ∨ g * x * g⁻¹ = v₂ ∨ g * x * g⁻¹ = v₃
    revert g
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  have hV_card : Nat.card V = 4 := by
    refine (Nat.card_congr (α := V) (β := Fin 4)
      { toFun := fun ⟨x, _⟩ =>
          if x = 1 then 0 else if x = v₁ then 1 else if x = v₂ then 2 else 3
        invFun := fun i =>
          match i with
          | ⟨0, _⟩ => ⟨1, Or.inl rfl⟩
          | ⟨1, _⟩ => ⟨v₁, Or.inr (Or.inl rfl)⟩
          | ⟨2, _⟩ => ⟨v₂, Or.inr (Or.inr (Or.inl rfl))⟩
          | ⟨3, _⟩ => ⟨v₃, Or.inr (Or.inr (Or.inr rfl))⟩
        left_inv := fun ⟨x, hx⟩ => by
          rcases hx with rfl | rfl | rfl | rfl <;> decide
        right_inv := fun i => by fin_cases i <;> decide }).trans (Nat.card_fin 4)
  have hV_sq : ∀ x ∈ V, x ^ 2 = 1 := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  have hH_card : Nat.card H = 3 := by
    refine (Nat.card_congr (α := H) (β := Fin 3)
      { toFun := fun ⟨x, _⟩ =>
          if x = 1 then 0 else if x = c then 1 else 2
        invFun := fun i =>
          match i with
          | ⟨0, _⟩ => ⟨1, Or.inl rfl⟩
          | ⟨1, _⟩ => ⟨c, Or.inr (Or.inl rfl)⟩
          | ⟨2, _⟩ => ⟨c * c, Or.inr (Or.inr rfl)⟩
        left_inv := fun ⟨x, hx⟩ => by
          rcases hx with rfl | rfl | rfl <;> decide
        right_inv := fun i => by fin_cases i <;> decide }).trans (Nat.card_fin 3)
  have hinf : V ⊓ H = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxV, hxH⟩
    rw [Subgroup.mem_bot]
    rcases hxV with rfl | rfl | rfl | rfl <;> rcases hxH with h | h | h <;> first | rfl | (exfalso; revert h; decide)
  have hA4_card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hsup : V ⊔ H = ⊤ := by
    have hall : ∀ x : alternatingGroup (Fin 4),
        ∃ v ∈ ({(1 : alternatingGroup (Fin 4)), v₁, v₂, v₃} : Finset _),
        ∃ h ∈ ({(1 : alternatingGroup (Fin 4)), c, c * c} : Finset _), x = v * h := by decide
    rw [eq_top_iff]
    intro x _
    rcases hall x with ⟨v, hv, h, hh, rfl⟩
    have hvV : v ∈ V := by simp only [Finset.mem_insert, Finset.mem_singleton] at hv; exact hv
    have hhH : h ∈ H := by simp only [Finset.mem_insert, Finset.mem_singleton] at hh; exact hh
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hvV) (Subgroup.mem_sup_right hhH)
  have htrans : ∀ x ∈ V, x ≠ 1 → ∀ y ∈ V, y ≠ 1 → ∃ h ∈ H, h * x * h⁻¹ = y := by
    intro x hx hx1 y hy hy1
    rcases hx with rfl | rfl | rfl | rfl
    · exact absurd rfl hx1
    · rcases hy with rfl | rfl | rfl | rfl
      · exact absurd rfl hy1
      · exact ⟨1, Or.inl rfl, by decide⟩
      · exact ⟨c, Or.inr (Or.inl rfl), by decide⟩
      · exact ⟨c * c, Or.inr (Or.inr rfl), by decide⟩
    · rcases hy with rfl | rfl | rfl | rfl
      · exact absurd rfl hy1
      · exact ⟨c * c, Or.inr (Or.inr rfl), by decide⟩
      · exact ⟨1, Or.inl rfl, by decide⟩
      · exact ⟨c, Or.inr (Or.inl rfl), by decide⟩
    · rcases hy with rfl | rfl | rfl | rfl
      · exact absurd rfl hy1
      · exact ⟨c, Or.inr (Or.inl rfl), by decide⟩
      · exact ⟨c * c, Or.inr (Or.inr rfl), by decide⟩
      · exact ⟨1, Or.inl rfl, by decide⟩
  exact ⟨V, H, hV_norm, hV_card, hV_sq, hH_card, hinf, hsup, htrans, hA4_card⟩

/-- §5.1 & §5.5 (Eq. 5.5): dyadic cyclic-inertia commutator identity `H' = [h₀, I]` and coset
equality `h₀ H' = {a h₀ a⁻¹ | a ∈ I}`, plus the explicit `A₄ = V ⋊ H` Klein-four semidirect
decomposition with transitive `H`-conjugation on `V \ {1}`. -/
theorem thm_5_1_5_5_commutator_fibre_and_a4_structure :
    (∀ (H : Type) [Group H] (I : Subgroup H),
      I.Normal → IsCyclic I →
      ∀ h₀ : H, I ⊔ Subgroup.zpowers h₀ = ⊤ →
      (∀ g : H, g ∈ commutator H ↔ ∃ a ∈ I, g = a * h₀ * a⁻¹ * h₀⁻¹) ∧
      (∀ x : H, (∃ g ∈ commutator H, x = h₀ * g) ↔ ∃ a ∈ I, x = a * h₀ * a⁻¹)) ∧
    (∃ V H : Subgroup (alternatingGroup (Fin 4)),
      V.Normal ∧ Nat.card V = 4 ∧ (∀ x ∈ V, x ^ 2 = 1) ∧
      Nat.card H = 3 ∧ V ⊓ H = ⊥ ∧ V ⊔ H = ⊤ ∧
      (∀ x ∈ V, x ≠ 1 → ∀ y ∈ V, y ≠ 1 → ∃ h ∈ H, h * x * h⁻¹ = y) ∧
      Nat.card (alternatingGroup (Fin 4)) = 12) :=
  ⟨fun _ _ I hInorm hIcyc h₀ hgen => dyadic_commutator_fibre I hInorm hIcyc h₀ hgen,
   a4_semidirect_structure⟩

end UniformPotentialModularity
