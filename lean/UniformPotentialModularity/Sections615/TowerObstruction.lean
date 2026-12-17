-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniformPotentialModularity.Core

import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

public section

/-!
# Sections 1.2, 6.1–6.5 & 8.6: Mixed Actions, Direct-Product Fitting Height, and `C₃ × S₃` Obstruction

Proves `thm_6_1_6_5_mixed_action_and_diagonal_subgroups`:
1. Coprime-to-6 characterization and `5 ≤ r ∧ 2 < φ(r)` for primes coprime to 6.
2. Exact direct-product Fitting height `HasFittingHeightLe (∀ i, G i) h ↔ ∀ i, HasFittingHeightLe (G i) h`
   and `HasExactFittingHeight (∀ i, G i) (univ.sup a)` for finite nonempty index types.
3. Direct-product subnormal functoriality `IsSubnormal (Subgroup.pi univ H) ↔ ∀ i, IsSubnormal (H i)`.
4. The `C₃ × S₃` non-normality obstruction forcing any `(1, τ)`-normalized subgroup of
   `J = ⟨(s, t)⟩` to be `⊥`.
-/

namespace UniformPotentialModularity

/-! ### Fitting Height Helpers -/

private lemma hasFittingHeightLe_of_surjective :
    ∀ {h : ℕ} {G Q : Type} [Group G] [Group Q] (f : G →* Q),
      Function.Surjective f → HasFittingHeightLe (G := G) h → HasFittingHeightLe (G := Q) h
  | 0, G, Q, _, _, f, hf, hfit => by
    cases hfit with
    | zero =>
      have : Subsingleton Q := ⟨fun a b => by
        obtain ⟨x, rfl⟩ := hf a
        obtain ⟨y, rfl⟩ := hf b
        rw [Subsingleton.elim x y]⟩
      exact HasFittingHeightLe.zero
  | k + 1, G, Q, _, _, f, hf, hfit => by
    cases hfit with
    | succ N hq =>
      let N' : Subgroup Q := N.map f
      have hN'norm : N'.Normal := ⟨fun y hy q => by
        obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨g, rfl⟩ := hf q
        exact ⟨g * x * g⁻¹, Subgroup.Normal.conj_mem inferInstance x hx g, by simp⟩⟩
      have hsurjN : Function.Surjective (f.subgroupMap N) := by
        rintro ⟨y, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      have hN'nilp : Group.IsNilpotent N' := Group.nilpotent_of_surjective (f.subgroupMap N) hsurjN
      let g : G ⧸ N →* Q ⧸ N' := QuotientGroup.map N N' f (Subgroup.le_comap_map f N)
      have hg : Function.Surjective g := by
        intro q
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨x, rfl⟩ := hf y
        exact ⟨QuotientGroup.mk x, rfl⟩
      exact HasFittingHeightLe.succ N' (hasFittingHeightLe_of_surjective g hg hq)

private lemma hasFittingHeightLe_mono {G : Type} [Group G] {a b : ℕ}
    (ha : HasFittingHeightLe (G := G) a) (hab : a ≤ b) :
    HasFittingHeightLe (G := G) b := by
  induction hab with
  | refl => exact ha
  | @step m _ ih =>
    have : Group.IsNilpotent (⊥ : Subgroup G) := inferInstance
    have hq : HasFittingHeightLe (G := G ⧸ (⊥ : Subgroup G)) m :=
      hasFittingHeightLe_of_surjective (QuotientGroup.mk' (⊥ : Subgroup G))
        QuotientGroup.mk_surjective ih
    exact HasFittingHeightLe.succ (⊥ : Subgroup G) hq

private lemma hasFittingHeightLe_pi {ι : Type} [Fintype ι] :
    ∀ (h : ℕ) (G : ι → Type) [∀ i, Group (G i)],
      (∀ i, HasFittingHeightLe (G := G i) h) → HasFittingHeightLe (G := ∀ i, G i) h
  | 0, G, _, h => by
    have : ∀ i, Subsingleton (G i) := fun i => by
      cases h i with
      | zero => infer_instance
    exact HasFittingHeightLe.zero
  | k + 1, G, _, h => by
    have hstep : ∀ i : ι, ∃ (N : Subgroup (G i)) (_ : N.Normal),
        Group.IsNilpotent N ∧ HasFittingHeightLe (G := G i ⧸ N) k := by
      intro i
      cases h i with
      | succ N hq => exact ⟨N, inferInstance, inferInstance, hq⟩
    choose N hNnorm hNnilp hNq using hstep
    have : ∀ i, (N i).Normal := hNnorm
    have : ∀ i, Group.IsNilpotent (N i) := hNnilp
    let Npi : Subgroup (∀ i, G i) := Subgroup.pi Set.univ N
    have hNpinorm : Npi.Normal :=
      ⟨fun x hx g i _ => (hNnorm i).conj_mem (x i) (hx i trivial) (g i)⟩
    let eN : (∀ i, N i) →* Npi :=
      { toFun := fun f => ⟨fun i => (f i : G i), fun i _ => (f i).2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have heN : Function.Surjective eN :=
      fun ⟨x, hx⟩ => ⟨fun i => ⟨x i, hx i trivial⟩, rfl⟩
    have : Group.IsNilpotent (∀ i, N i) := Group.isNilpotent_pi
    have hNpinilp : Group.IsNilpotent Npi := Group.nilpotent_of_surjective eN heN
    have hpi_q : HasFittingHeightLe (G := ∀ i, G i ⧸ N i) k :=
      hasFittingHeightLe_pi k (fun i => G i ⧸ N i) hNq
    let φ : (∀ i, G i) ⧸ Npi →* ∀ i, G i ⧸ N i :=
      QuotientGroup.lift Npi
        (MonoidHom.pi fun i => (QuotientGroup.mk' (N i)).comp (Pi.evalMonoidHom G i))
        (fun x hx => by
          funext i
          exact (QuotientGroup.eq_one_iff (x i)).mpr (hx i trivial))
    have hφ_bij : Function.Bijective φ := by
      constructor
      · intro a b hab
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
        rw [QuotientGroup.eq]
        intro i _
        have hi : (QuotientGroup.mk (x i) : G i ⧸ N i) = QuotientGroup.mk (y i) :=
          congrFun hab i
        exact QuotientGroup.eq.mp hi
      · intro q
        have hlift : ∀ i, ∃ g : G i, QuotientGroup.mk g = q i :=
          fun i => QuotientGroup.mk_surjective (q i)
        choose g hg using hlift
        exact ⟨QuotientGroup.mk g, funext hg⟩
    let eQ : (∀ i, G i ⧸ N i) ≃* (∀ i, G i) ⧸ Npi :=
      (MulEquiv.ofBijective φ hφ_bij).symm
    have hq_pi : HasFittingHeightLe (G := (∀ i, G i) ⧸ Npi) k :=
      hasFittingHeightLe_of_surjective eQ.toMonoidHom eQ.surjective hpi_q
    exact HasFittingHeightLe.succ Npi hq_pi

/-! ### Direct-Product Subnormal Helpers -/

private lemma isSubnormal_map_of_surjective {G Q : Type*} [Group G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) {H : Subgroup G} (hH : IsSubnormal H) :
    IsSubnormal (H.map f) := by
  induction hH with
  | top =>
    rw [Subgroup.map_top_of_surjective f hf]
    exact IsSubnormal.top
  | @normal_of H₁ H₂ _ hH₁₂ hnorm ih =>
    refine IsSubnormal.normal_of ih (Subgroup.map_mono hH₁₂) ?_
    constructor
    rintro ⟨a, ha⟩ ha' ⟨b, hb⟩
    obtain ⟨x, hxH₁, rfl⟩ := ha'
    obtain ⟨y, hyH₂, rfl⟩ := hb
    change f y * f x * (f y)⁻¹ ∈ H₁.map f
    rw [← map_inv, ← map_mul, ← map_mul]
    have hconj : y * x * y⁻¹ ∈ H₁ := by
      have hx' : (⟨x, hH₁₂ hxH₁⟩ : H₂) ∈ H₁.subgroupOf H₂ := hxH₁
      exact hnorm.conj_mem ⟨x, hH₁₂ hxH₁⟩ hx' ⟨y, hyH₂⟩
    exact ⟨y * x * y⁻¹, hconj, rfl⟩

private inductive IsSubnormalLe {G : Type*} [Group G] : ℕ → Subgroup G → Prop
  | top (k : ℕ) : IsSubnormalLe k ⊤
  | normal_of {k : ℕ} {H K : Subgroup G} (hK : IsSubnormalLe k K) (hHK : H ≤ K)
      (hnorm : (H.subgroupOf K).Normal) : IsSubnormalLe (k + 1) H

private lemma isSubnormalLe_mono {G : Type*} [Group G] {k l : ℕ} {H : Subgroup G}
    (h : IsSubnormalLe k H) (hkl : k ≤ l) : IsSubnormalLe l H := by
  induction hkl with
  | refl => exact h
  | @step m _ ih =>
    refine IsSubnormalLe.normal_of ih le_rfl ?_
    constructor
    intro a _ g
    exact (g * a * g⁻¹).2

private lemma isSubnormal_iff_exists_le {G : Type*} [Group G] {H : Subgroup G} :
    IsSubnormal H ↔ ∃ k : ℕ, IsSubnormalLe k H := by
  constructor
  · intro h
    induction h with
    | top => exact ⟨0, IsSubnormalLe.top 0⟩
    | normal_of _ hHK hnorm ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, IsSubnormalLe.normal_of hk hHK hnorm⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | top _ => exact IsSubnormal.top
    | normal_of _ hHK hnorm ih => exact IsSubnormal.normal_of ih hHK hnorm

private lemma isSubnormalLe_zero_eq_top {G : Type*} [Group G] {H : Subgroup G}
    (h : IsSubnormalLe 0 H) : H = ⊤ := by
  cases h
  rfl

private lemma isSubnormalLe_succ_inv {G : Type*} [Group G] {k : ℕ} {H : Subgroup G}
    (h : IsSubnormalLe (k + 1) H) :
    ∃ K : Subgroup G, IsSubnormalLe k K ∧ H ≤ K ∧ (H.subgroupOf K).Normal := by
  cases h with
  | top =>
    refine ⟨⊤, IsSubnormalLe.top k, le_rfl, ?_⟩
    constructor
    intro _ _ _
    exact trivial
  | normal_of hK hHK hnorm => exact ⟨_, hK, hHK, hnorm⟩

private lemma isSubnormalLe_pi {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] :
    ∀ (k : ℕ) (H : ∀ i, Subgroup (G i)),
      (∀ i, IsSubnormalLe k (H i)) → IsSubnormalLe k (Subgroup.pi Set.univ H)
  | 0, H, h => by
    have htop : Subgroup.pi Set.univ H = ⊤ := by
      rw [eq_top_iff]
      intro x _ i _
      change x i ∈ H i
      rw [isSubnormalLe_zero_eq_top (h i)]
      trivial
    rw [htop]
    exact IsSubnormalLe.top 0
  | k + 1, H, h => by
    have hstep : ∀ i : ι, ∃ K : Subgroup (G i),
        IsSubnormalLe k K ∧ H i ≤ K ∧ ((H i).subgroupOf K).Normal :=
      fun i => isSubnormalLe_succ_inv (h i)
    choose K hK hHK hnorm using hstep
    have hKpi : IsSubnormalLe k (Subgroup.pi Set.univ K) := isSubnormalLe_pi G k K hK
    have hle : Subgroup.pi Set.univ H ≤ Subgroup.pi Set.univ K :=
      fun x hx i hi => hHK i (hx i hi)
    refine IsSubnormalLe.normal_of hKpi hle ?_
    constructor
    rintro ⟨a, haK⟩ haH ⟨b, hbK⟩ i _
    have hi := (hnorm i).conj_mem ⟨a i, haK i trivial⟩ (haH i trivial) ⟨b i, hbK i trivial⟩
    exact hi

/-! ### `C₃ × S₃` Non-Normality Helpers -/

private lemma perm_fin3_conj_three_cycle_of_pow (t τ : Equiv.Perm (Fin 3))
    (ht3 : t ^ (3 : ℕ) = 1) (ht1 : t ≠ 1) (hτ : Equiv.Perm.sign τ = -1) :
    τ * t * τ⁻¹ = t⁻¹ := by
  revert t τ ht3 ht1 hτ
  decide

private lemma zmod3_ne_one_pow_three (s : Multiplicative (ZMod 3)) : s ^ (3 : ℕ) = 1 := by
  revert s
  decide

private lemma perm_fin3_pow_three {t : Equiv.Perm (Fin 3)} (ht : orderOf t = 3) :
    t ^ (3 : ℕ) = 1 := by
  have h := pow_orderOf_eq_one t
  rwa [ht] at h

/-- §1.2 (Eq. 1.1), §6.1–6.5, §8.6 (Eqs. 8.4–8.5): coprime-to-6 prime arithmetic & totient bound
`φ(r) > 2`, exact direct-product Fitting height `max_{i ∈ I} a_i`, direct-product subnormal
functoriality, and the `C₃ × S₃` non-normality obstruction forcing any conjugation-normalized
subgroup of `J = ⟨(s, t)⟩` to be trivial. -/
theorem thm_6_1_6_5_mixed_action_and_diagonal_subgroups :
    (∀ n : ℕ, Nat.Coprime n 6 ↔ ¬ 2 ∣ n ∧ ¬ 3 ∣ n) ∧
    (∀ r : ℕ, Nat.Prime r → Nat.Coprime r 6 → 5 ≤ r ∧ 2 < Nat.totient r) ∧
    (∀ (ι : Type) [Fintype ι] [Nonempty ι] (G : ι → Type) [∀ i, Group (G i)] (h : ℕ),
      HasFittingHeightLe (G := ∀ i, G i) h ↔ ∀ i, HasFittingHeightLe (G := G i) h) ∧
    (∀ (ι : Type) [Fintype ι] [Nonempty ι] (G : ι → Type) [∀ i, Group (G i)]
      (a : ι → ℕ), (∀ i, HasExactFittingHeight (G i) (a i)) →
      HasExactFittingHeight (∀ i, G i) (Finset.univ.sup a)) ∧
    (∀ (ι : Type) [Fintype ι] (G : ι → Type) [∀ i, Group (G i)]
      (H : ∀ i, Subgroup (G i)),
      IsSubnormal (Subgroup.pi Set.univ H) ↔ ∀ i, IsSubnormal (H i)) ∧
    (∀ (s : Multiplicative (ZMod 3)) (t τ : Equiv.Perm (Fin 3)),
      s ≠ 1 → orderOf t = 3 → Equiv.Perm.sign τ = -1 →
      let J : Subgroup (Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)) := Subgroup.zpowers (s, t)
      (((1 : Multiplicative (ZMod 3)), τ) * (s, t) * ((1 : Multiplicative (ZMod 3)), τ)⁻¹ = (s, t⁻¹)) ∧
      (((1 : Multiplicative (ZMod 3)), τ) * (s, t) * ((1 : Multiplicative (ZMod 3)), τ)⁻¹ ∉ J) ∧
      (∀ K : Subgroup (Multiplicative (ZMod 3) × Equiv.Perm (Fin 3)),
        K ≤ J → (∀ k ∈ K, ((1 : Multiplicative (ZMod 3)), τ) * k * ((1 : Multiplicative (ZMod 3)), τ)⁻¹ ∈ K) → K = ⊥)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have h6 : (6 : ℕ) = 2 * 3 := rfl
    rw [h6, Nat.coprime_mul_iff_right]
    have h2 : n.Coprime 2 ↔ ¬ 2 ∣ n := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    have h3 : n.Coprime 3 ↔ ¬ 3 ∣ n := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    rw [h2, h3]
  · intro r hr hcop
    have h2 : ¬ 2 ∣ r := fun h => by
      have := Nat.dvd_gcd h (by decide : 2 ∣ 6)
      rw [hcop.gcd_eq_one] at this
      omega
    have h3 : ¬ 3 ∣ r := fun h => by
      have := Nat.dvd_gcd h (by decide : 3 ∣ 6)
      rw [hcop.gcd_eq_one] at this
      omega
    have hr5 : 5 ≤ r := by
      have hr2 := hr.two_le
      by_contra hlt
      push Not at hlt
      interval_cases r <;> simp_all
    refine ⟨hr5, ?_⟩
    rw [Nat.totient_prime hr]
    omega
  · intro ι _ _ G _ h
    constructor
    · intro hpi i
      exact hasFittingHeightLe_of_surjective (Pi.evalMonoidHom G i) (Function.surjective_eval i) hpi
    · exact hasFittingHeightLe_pi h G
  · intro ι _ _ G _ a ha
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty a
    have h1 : 1 ≤ Finset.univ.sup a := by
      rw [hi₀]
      exact (ha i₀).1
    have hle : HasFittingHeightLe (G := ∀ i, G i) (Finset.univ.sup a) := by
      apply hasFittingHeightLe_pi (Finset.univ.sup a) G
      intro i
      exact hasFittingHeightLe_mono (ha i).2.1 (Finset.le_sup (f := a) (Finset.mem_univ i))
    have hnot : ¬ HasFittingHeightLe (G := ∀ i, G i) (Finset.univ.sup a - 1) := by
      intro hlt
      have hi₀_lt : HasFittingHeightLe (G := G i₀) (a i₀ - 1) := by
        rw [← hi₀]
        exact hasFittingHeightLe_of_surjective (Pi.evalMonoidHom G i₀)
          (Function.surjective_eval i₀) hlt
      exact (ha i₀).2.2 hi₀_lt
    exact ⟨h1, hle, hnot⟩
  · intro ι _ G _ H
    classical
    constructor
    · intro hpi i
      have hmap := isSubnormal_map_of_surjective (Pi.evalMonoidHom G i) (Function.surjective_eval i) hpi
      have heq : (Subgroup.pi Set.univ H).map (Pi.evalMonoidHom G i) = H i := by
        ext x
        constructor
        · rintro ⟨f, hf, rfl⟩
          exact hf i trivial
        · intro hx
          refine ⟨fun j => if h : j = i then h ▸ x else 1, ?_, by simp⟩
          intro j _
          by_cases h : j = i
          · subst h; simpa using hx
          · simp [h]
      rwa [heq] at hmap
    · intro hall
      have hex : ∀ i, ∃ k, IsSubnormalLe k (H i) :=
        fun i => isSubnormal_iff_exists_le.mp (hall i)
      choose k hk using hex
      let M : ℕ := Finset.univ.sup k
      have hM : ∀ i, IsSubnormalLe M (H i) :=
        fun i => isSubnormalLe_mono (hk i) (Finset.le_sup (f := k) (Finset.mem_univ i))
      exact isSubnormal_iff_exists_le.mpr ⟨M, isSubnormalLe_pi G M H hM⟩
  · intro s t τ hs ht hτ J
    have ht3 : t ^ (3 : ℕ) = 1 := perm_fin3_pow_three ht
    have ht1 : t ≠ 1 := by
      intro h
      rw [h, orderOf_one] at ht
      omega
    have hconj : ((1 : Multiplicative (ZMod 3)), τ) * (s, t) *
        ((1 : Multiplicative (ZMod 3)), τ)⁻¹ = (s, t⁻¹) := by
      apply Prod.ext
      · simp
      · exact perm_fin3_conj_three_cycle_of_pow t τ ht3 ht1 hτ
    have hpow3 : (s, t) ^ (3 : ℕ) = 1 := by
      apply Prod.ext
      · exact zmod3_ne_one_pow_three s
      · exact ht3
    have hst_mem_cases : ∀ x ∈ J, x = 1 ∨ x = (s, t) ∨ x = (s, t)⁻¹ := by
      intro x hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hzpow3 : (s, t) ^ (3 : ℤ) = 1 := by simpa using hpow3
      have hmod : (s, t) ^ k = (s, t) ^ (k % 3) := by
        have hk : k = 3 * (k / 3) + k % 3 := (Int.mul_ediv_add_emod k 3).symm
        conv_lhs => rw [hk, zpow_add, zpow_mul, hzpow3, one_zpow, one_mul]
      rw [hmod]
      have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
      have h3 : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
      have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hcases with h | h | h
      · left; simp [h]
      · right; left; simp [h]
      · right; right
        rw [h]
        have h2 : (s, t) ^ (2 : ℤ) * (s, t) = 1 := by
          have : (s, t) ^ (2 : ℤ) * (s, t) = (s, t) ^ (3 : ℤ) := by group
          rw [this, hzpow3]
        exact eq_inv_of_mul_eq_one_left h2
    have hnotmem : ((1 : Multiplicative (ZMod 3)), τ) * (s, t) *
        ((1 : Multiplicative (ZMod 3)), τ)⁻¹ ∉ J := by
      rw [hconj]
      intro hmem
      rcases hst_mem_cases (s, t⁻¹) hmem with h1 | h2 | h3
      · exact hs (congrArg Prod.fst h1)
      · have htinv : t⁻¹ = t := congrArg Prod.snd h2
        have ht2 : t ^ (2 : ℕ) = 1 := by
          calc
            t ^ (2 : ℕ) = t * t := sq t
            _ = t * t⁻¹ := by rw [htinv]
            _ = 1 := mul_inv_cancel t
        have h3dvd2 : 3 ∣ 2 := by
          rw [← ht]
          exact orderOf_dvd_of_pow_eq_one ht2
        omega
      · have hsinv : s = s⁻¹ := congrArg Prod.fst h3
        have hs2 : s ^ (2 : ℕ) = 1 := by
          calc
            s ^ (2 : ℕ) = s * s := sq s
            _ = s * s⁻¹ := by rw [← hsinv]
            _ = 1 := mul_inv_cancel s
        have hs1 : s = 1 := by
          calc
            s = s * (s ^ (2 : ℕ)) := by rw [hs2, mul_one]
            _ = s ^ (3 : ℕ) := (pow_succ' s 2).symm
            _ = 1 := zmod3_ne_one_pow_three s
        exact hs hs1
    refine ⟨hconj, hnotmem, ?_⟩
    intro K hKJ hKnorm
    by_contra hKne
    have hex : ∃ k ∈ K, k ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hKne
      rw [eq_bot_iff]
      exact hall
    obtain ⟨k, hkK, hkne⟩ := hex
    have hstK : (s, t) ∈ K := by
      rcases hst_mem_cases k (hKJ hkK) with h1 | h2 | h3
      · exact absurd h1 hkne
      · rwa [← h2]
      · have hinv : k⁻¹ ∈ K := K.inv_mem hkK
        rw [h3, inv_inv] at hinv
        exact hinv
    exact hnotmem (hKJ (hKnorm (s, t) hstK))

end UniformPotentialModularity
