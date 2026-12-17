-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Solvable
public import TauCeti.GroupTheory.Elementary
public import TauCeti.GroupTheory.Frattini
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
public import TauCeti.RepresentationTheory.Induction.Brauer.Induction
public import TauCeti.RepresentationTheory.Induction.Monomial

import Mathlib.Tactic

public section

/-!
# Sections 2.2, 3.2, 6.7, 11 & 15.4: Brauer Induction, Dimension-Zero Virtual Characters, and Frattini Kernel Control

Uses `TauCeti`'s Brauer induction (`TauCeti.RepresentationTheory.Induction.Brauer.Induction`),
nilpotent monomiality (`Monomial`), norm-one irreducibility (`CharacterTable.VirtualCharacter`),
and Frattini `p`-group kernel theorems (`TauCeti.GroupTheory.Frattini`) to formalize standalone
finite-group character and Frattini results relevant to Theorems A, K, L, N and Corollary D:

1. `brauer_character_induction_elementary_and_solvable`: Integral Brauer induction for every
   `FDRep k G` character into elementary subgroups, each of which is nilpotent, solvable, and
   monomial on irreducibles (§2.2, §6.7, §15.4).
2. `brauer_virtual_character_elementary_surjective`: Exact equality and direct-sum surjectivity of
   Brauer induction from elementary subgroups onto `virtualCharacters k G` (§6.7, Thm. K).
3. `brauer_dim_zero_and_triv_minus_reg_induction`: Explicit regular character `regChar k G` and
   dimension-zero virtual character `trivMinusRegChar k G = |G| · 1 - Reg_G`, proving exact
   evaluation (`0` at `1`, `|G|` off `1`) and integral Brauer membership (allowing arbitrary
   virtual inducing degrees) for `trivMinusRegChar` and every dimension-zero virtual character
   (Thm. K, §11; projection identity (11.2) and analytic transfers remain external).
4. `brauer_tensor_and_norm_one_irreducibility`: Closure of elementary Brauer induction under
   character products, plus `TauCeti`'s norm-one irreducibility theorem realizing any virtual
   character with `⟨f, f⟩ = 1` and natural degree as an actual simple representation (§2.2, §15.4).
5. `frattini_pgroup_automorphism_lifting`: Frattini non-generator lifting, automorphism order
   divisibility `|H| ∣ |N|^|ι|`, and `p`-group control of the kernel of
   `MulAut G →* MulAut (G ⧸ frattini G)` for finite `p`-groups (without asserting that arbitrary
   quotient automorphisms lift to `G`).
6. `frattini_minimal_supplement_solvable_via_tauceti`: Adds explicit §3.2 Frattini containment
   `(S ⊓ P).subgroupOf S ≤ frattini S`, nilpotence of `(S ⊓ P).subgroupOf S`, and `TauCeti`
   generating-family lifting modulo `(S ⊓ P).subgroupOf S` (alongside solvability of `S`, which is
   already proved in the standalone pure-Mathlib baseline `thm_3_1_subdirect_solvable_and_frattini_supplement`).

Scope boundary: these standalone finite-algebra results do not formalize Eq. (11.2), analytic
transfers, or remove full baseline interface premises from the standalone pure-Mathlib library.
-/

namespace UniformPotentialModularityTauCeti

open TauCeti

/-- Explicit regular character `Reg_G = Ind_⊥^G 1` on a finite group `G`. -/
@[expose] noncomputable def regChar (k G : Type*) [Field k] [Group G] [Finite G] : G → k :=
  Subgroup.indClassFun (⊥ : Subgroup G) (fun _ => (1 : k))

/-- Explicit dimension-zero virtual character `|G| · 1 - Reg_G` (Theorem K, §11). -/
@[expose] noncomputable def trivMinusRegChar (k G : Type*) [Field k] [Group G] [Finite G] : G → k :=
  (fun _ => (Nat.card G : k)) - regChar k G

/-- **Integral Brauer Induction & Elementary Solvability / Monomiality (§2.2, §6.7, §15.4):**
Over an algebraically closed characteristic-zero field `k`, every character of a finite group `G`
is an integral combination of characters induced from elementary subgroups; every elementary
subgroup is nilpotent and solvable, and every irreducible representation of an elementary subgroup
has monomial character induced from a linear character of a subgroup. -/
theorem brauer_character_induction_elementary_and_solvable
    (k G : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] :
    (∀ V : FDRep k G,
      V.character ∈ ClassFunction.indCharacterSpanInt k G (fun E => IsElementary E)) ∧
    (∀ E : Subgroup G, IsElementary E → Group.IsNilpotent E ∧ Group.IsSolvable E) ∧
    (∀ E : Subgroup G, IsElementary E →
      ∀ W : FDRep k E, CategoryTheory.Simple W →
        ∃ (H : Subgroup E) (χ : H →* kˣ),
          W.character = Subgroup.indClassFun H (fun h => (χ h : k))) := by
  refine ⟨fun V => ClassFunction.character_mem_indCharacterSpanInt_isElementary V, ?_, ?_⟩
  · intro E hE
    exact ⟨hE.isNilpotent, hE.isSolvable⟩
  · intro E hE W hW
    have : Group.IsNilpotent E := hE.isNilpotent
    exact FDRep.exists_character_eq_indClassFun_of_isNilpotent W

/-- **Direct-Sum Surjectivity of Elementary Brauer Induction (§6.7, Thm. K, §15.4):**
The lattice of virtual characters induced from elementary subgroups equals `virtualCharacters k G`,
and the bundled direct-sum induction map from elementary subgroups is surjective. -/
theorem brauer_virtual_character_elementary_surjective
    (k G : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] :
    ClassFunction.indVirtualCharacters k G (fun E => IsElementary E) =
      virtualCharacters k G ∧
    Function.Surjective
      (ClassFunction.indVirtualCharacterDirectSumAddHom k G (fun E => IsElementary E)) :=
  ⟨ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary,
   ClassFunction.indVirtualCharacterDirectSumAddHom_isElementary_surjective⟩

/-- **Regular Character, `|G| · 1 - Reg_G`, and Dimension-Zero Brauer Induction (Thm. K, §11):**
The regular character evaluates to `|G|` at `1` and `0` elsewhere; `|G| · 1 - Reg_G` vanishes at
`1`, equals `|G|` on `G \ {1}`, and lies in the elementary Brauer induction lattice along with
every dimension-zero virtual character of `G`. -/
theorem brauer_dim_zero_and_triv_minus_reg_induction
    (k G : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] :
    (regChar k G 1 = (Nat.card G : k) ∧ ∀ g : G, g ≠ 1 → regChar k G g = 0) ∧
    (trivMinusRegChar k G 1 = 0 ∧ ∀ g : G, g ≠ 1 → trivMinusRegChar k G g = (Nat.card G : k)) ∧
    trivMinusRegChar k G ∈ ClassFunction.indVirtualCharacters k G (fun E => IsElementary E) ∧
    (∀ ψ : G → k, ψ ∈ virtualCharacters k G → ψ 1 = 0 →
      ψ ∈ ClassFunction.indVirtualCharacters k G (fun E => IsElementary E)) := by
  have hreg_one : regChar k G 1 = (Nat.card G : k) := by
    let _ : Fintype (G ⧸ (⊥ : Subgroup G)) := Fintype.ofFinite _
    dsimp only [regChar]
    rw [Subgroup.indClassFun_apply]
    simp only [mul_one, inv_mul_cancel, Subgroup.one_mem, ↓reduceDIte, Finset.sum_const,
      nsmul_eq_mul]
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_congr QuotientGroup.quotientBot.toEquiv]
  have hreg_ne : ∀ g : G, g ≠ 1 → regChar k G g = 0 := by
    intro g hg
    dsimp only [regChar]
    rw [Subgroup.indClassFun_apply]
    apply Finset.sum_eq_zero
    intro x _
    have hnotmem : x.out⁻¹ * g * x.out ∉ (⊥ : Subgroup G) := by
      intro hmem
      rw [Subgroup.mem_bot] at hmem
      apply hg
      have : x.out * (x.out⁻¹ * g * x.out) * x.out⁻¹ = 1 := by rw [hmem]; group
      simpa [mul_assoc] using this
    simp [hnotmem]
  have hreg_mem : regChar k G ∈ virtualCharacters k G := by
    dsimp only [regChar]
    exact Subgroup.indClassFun_mem_virtualCharacters (⊥ : Subgroup G)
      (one_mem_virtualCharacters (k := k) (G := (⊥ : Subgroup G)))
  have hconst_mem : (fun _ : G => (Nat.card G : k)) ∈ virtualCharacters k G := by
    have h1 : (1 : G → k) ∈ virtualCharacters k G := one_mem_virtualCharacters
    have hns : (Nat.card G) • (1 : G → k) ∈ virtualCharacters k G :=
      (virtualCharacters k G).nsmul_mem h1 (Nat.card G)
    convert hns using 1
    funext g
    simp
  have htriv_mem : trivMinusRegChar k G ∈ virtualCharacters k G :=
    (virtualCharacters k G).sub_mem hconst_mem hreg_mem
  have hbrauer : ClassFunction.indVirtualCharacters k G (fun E => IsElementary E) =
      virtualCharacters k G :=
    ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary
  refine ⟨⟨hreg_one, hreg_ne⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [trivMinusRegChar, hreg_one]
  · intro g hg
    simp [trivMinusRegChar, hreg_ne g hg]
  · rw [hbrauer]
    exact htriv_mem
  · intro ψ hψ _
    rw [hbrauer]
    exact hψ

/-- **Virtual Character Products and Norm-One Irreducibility (§2.2, §6.7, §15.4):**
The product of any two virtual characters lies in the elementary Brauer induction lattice, and any
virtual character of norm `⟨f, f⟩ = 1` with natural-number degree is realized as the character of
an actual simple representation `V : FDRep k G` with `finrank k (V ⟶ V) = 1`. -/
theorem brauer_tensor_and_norm_one_irreducibility
    (k G : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] :
    (∀ f₁ f₂ : G → k, f₁ ∈ virtualCharacters k G → f₂ ∈ virtualCharacters k G →
      f₁ * f₂ ∈ ClassFunction.indVirtualCharacters k G (fun E => IsElementary E)) ∧
    (∀ (f : ClassFunction k G),
      (f : G → k) ∈ virtualCharacters k G →
      ClassFunction.characterPairing f f = 1 →
      ∀ n : ℕ, (f : G → k) 1 = n →
      ∃ V : FDRep k G, CategoryTheory.Simple V ∧ Module.finrank k (V ⟶ V) = 1 ∧
        V.character = f) := by
  refine ⟨?_, ?_⟩
  · intro f₁ f₂ hf₁ hf₂
    rw [ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary]
    exact mul_mem_virtualCharacters hf₁ hf₂
  · intro f hf hnorm n hn
    exact exists_simple_character_eq_of_characterPairing_self_eq_one hf hnorm hn

/-- **Frattini `p`-Group Automorphism Kernel Control (§3.2, Theorem A):**
Packages `TauCeti.GroupTheory.Frattini`: generating-set lifting modulo any `N ≤ frattini G`,
order divisibility `|H| ∣ |N|^|ι|`, `p`-group preservation for automorphism groups acting trivially
modulo a `p`-subgroup of `frattini G`, and `p`-group control of the kernel of
`MulAut G →* MulAut (G ⧸ frattini G)` for finite `p`-groups (without asserting that arbitrary
quotient automorphisms lift). -/
theorem frattini_pgroup_automorphism_lifting :
    (∀ (G ι : Type) [Group G] [Finite G] (N : Subgroup G) (s y : ι → G),
      Subgroup.closure (Set.range s) = ⊤ → N ≤ frattini G →
      (∀ i, (y i : G ⧸ N) = s i) → Subgroup.closure (Set.range y) = ⊤) ∧
    (∀ (G ι : Type) [Group G] [Finite G] [Finite ι] (N : Subgroup G) (H : Subgroup (MulAut G))
      (s : ι → G),
      Subgroup.closure (Set.range s) = ⊤ → N ≤ frattini G →
      (∀ α ∈ H, ∀ x : G, (α x : G ⧸ N) = x) →
      Nat.card H ∣ Nat.card N ^ Nat.card ι) ∧
    (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (N : Subgroup G)
      (H : Subgroup (MulAut G)),
      N ≤ frattini G → IsPGroup p N →
      (∀ α ∈ H, ∀ x : G, (α x : G ⧸ N) = x) → IsPGroup p H) ∧
    (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
      IsPGroup p G → IsPGroup p (MulAut.mapQuotient (frattini G)).ker) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G ι _ _ N s y hs hN hy
    exact closure_range_eq_top_of_le_frattini hs hN hy
  · intro G ι _ _ _ N H s hs hN hH
    exact card_dvd_card_pow_of_le_frattini hs hN hH
  · intro G _ _ p _ N H hN hNp hH
    exact isPGroup_of_le_frattini hN hNp hH
  · intro G _ _ p _ hG
    exact hG.isPGroup_ker_mapQuotient_frattini

/-- **Frattini Minimal Supplement Containment, Nilpotence, and Generator Lifting (§3.2, Theorem A):**
If `G` is finite, `P ⊴ G` has solvable quotient `G ⧸ P`, and `S ≤ G` is minimal with `S ⊔ P = ⊤`,
adds explicit Frattini containment `(S ⊓ P).subgroupOf S ≤ frattini S`, nilpotence of
`(S ⊓ P).subgroupOf S`, and `TauCeti.closure_range_eq_top_of_le_frattini` generator lifting modulo
`(S ⊓ P).subgroupOf S`, alongside solvability of `S` (already proved in the standalone pure-Mathlib baseline
`thm_3_1_subdirect_solvable_and_frattini_supplement`). -/
theorem frattini_minimal_supplement_solvable_via_tauceti
    {G : Type} [Group G] [Finite G] (P : Subgroup G) [P.Normal] [Group.IsSolvable (G ⧸ P)]
    (S : Subgroup G) (hSP : S ⊔ P = ⊤) (hmin : ∀ T : Subgroup G, T < S → T ⊔ P ≠ ⊤) :
    (S ⊓ P).subgroupOf S ≤ frattini S ∧
    Group.IsNilpotent ((S ⊓ P).subgroupOf S) ∧
    (∀ (ι : Type) (s y : ι → S),
      Subgroup.closure (Set.range s) = ⊤ →
      (∀ i, (y i : S ⧸ (S ⊓ P).subgroupOf S) = s i) →
      Subgroup.closure (Set.range y) = ⊤) ∧
    Group.IsSolvable S := by
  have hle_frat : (S ⊓ P).subgroupOf S ≤ frattini S := by
    rw [frattini, Order.radical]
    refine le_iInf fun M => le_iInf fun hM => ?_
    by_contra hnot
    have hMS_lt : M.map S.subtype < S := by
      refine lt_of_le_of_ne (fun x ⟨a, _, hx⟩ => hx ▸ a.2) ?_
      intro heq
      apply hM.ne_top
      rw [eq_top_iff]
      intro a _
      have ha : (a : G) ∈ M.map S.subtype := by rw [heq]; exact a.2
      obtain ⟨b, hbM, hba⟩ := ha
      have hbeqa : b = a := Subtype.ext hba
      rwa [← hbeqa]
    have hsup_ne : M.map S.subtype ⊔ P ≠ ⊤ := hmin (M.map S.subtype) hMS_lt
    have hM_sup : M ⊔ (S ⊓ P).subgroupOf S = ⊤ :=
      hM.2 (M ⊔ (S ⊓ P).subgroupOf S)
        (lt_of_le_of_ne le_sup_left (fun h => hnot (le_sup_right.trans h.symm.le)))
    apply hsup_ne
    rw [eq_top_iff, ← hSP, sup_le_iff]
    refine ⟨?_, le_sup_right⟩
    have hmap_top : S ≤ Subgroup.map S.subtype (M ⊔ (S ⊓ P).subgroupOf S) :=
      fun x hxS => ⟨⟨x, hxS⟩, hM_sup.symm ▸ trivial, rfl⟩
    refine hmap_top.trans ?_
    rw [Subgroup.map_sup]
    refine sup_le le_sup_left ?_
    rintro x ⟨a, haSP, rfl⟩
    exact Subgroup.mem_sup_right haSP.2
  have hnilp_frat : Group.IsNilpotent (frattini S) := frattini_nilpotent
  have hnilp_int : Group.IsNilpotent ((S ⊓ P).subgroupOf S) := by
    let sub : Subgroup (frattini S) := ((S ⊓ P).subgroupOf S).subgroupOf (frattini S)
    have : Group.IsNilpotent sub := inferInstance
    exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle_frat)
  have hsolv_int : Group.IsSolvable ((S ⊓ P).subgroupOf S) := inferInstance
  have hnorm_int : ((S ⊓ P).subgroupOf S).Normal := by
    constructor
    rintro ⟨x, hxS⟩ ⟨_, hxP⟩ ⟨g, hgS⟩
    exact ⟨S.mul_mem (S.mul_mem hgS hxS) (S.inv_mem hgS),
      Subgroup.Normal.conj_mem inferInstance x hxP g⟩
  let φ : S →* G ⧸ P := (QuotientGroup.mk' P).comp S.subtype
  have hker : φ.ker = (S ⊓ P).subgroupOf S := by
    ext ⟨x, hxS⟩
    simp [φ, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hsolv_quot : Group.IsSolvable (S ⧸ (S ⊓ P).subgroupOf S) := by
    let ψ : S ⧸ (S ⊓ P).subgroupOf S →* G ⧸ P :=
      QuotientGroup.lift ((S ⊓ P).subgroupOf S) φ (fun x hx => by
        rw [← hker] at hx
        exact hx)
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_one]
      intro q hq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [QuotientGroup.eq_one_iff]
      rw [← hker]
      exact hq
    exact Group.isSolvable_of_isSolvable_injective hψ_inj
  have hsolv_S : Group.IsSolvable S :=
    Group.isSolvable_of_subgroup_quotient ((S ⊓ P).subgroupOf S)
  refine ⟨hle_frat, hnilp_int, ?_, hsolv_S⟩
  intro ι s y hs hy
  exact closure_range_eq_top_of_le_frattini hs hle_frat hy

end UniformPotentialModularityTauCeti
