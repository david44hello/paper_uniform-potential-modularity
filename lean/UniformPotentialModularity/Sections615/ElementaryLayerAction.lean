-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniformPotentialModularity.Core

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

public section

/-!
# Section 13.1: Subnormal Trivial Action on Minimal `H`-Invariant Subgroups & Layer Order Bounds

Proves `thm_13_1_subnormal_trivial_action_and_layer_order`:
1. If `K ≤ H`, `K ≤ N`, `K ⊴ H`, `K ◁◁ N`, and `M ≤ N` is a minimal `H`-invariant subgroup normal
   in `N` with `M ⊓ K = ⊥`, then `K` centralizes `M`.
2. For prime `p` and finite `H`, `ThmLLayerActionCond p φ` forces odd image order for odd `p`,
   coprime-to-6 image order for `p > 3`, and order dividing `3` on 3-elements for `p = 2`.
-/

namespace UniformPotentialModularity

private lemma exists_nontrivial_centralizer_of_subnormal_disjoint
    {N : Type*} [Group N] {M : Subgroup N} [M.Normal] (hMne : M ≠ ⊥) :
    ∀ {L : Subgroup N}, IsSubnormal L → M ⊓ L = ⊥ →
      ∃ m ∈ M, m ≠ 1 ∧ ∀ l ∈ L, l * m * l⁻¹ = m := by
  intro L hL
  induction hL with
  | top =>
    intro hdisj
    rw [inf_top_eq] at hdisj
    exact absurd hdisj hMne
  | @normal_of L₁ L₂ hL₂ hL₁₂ hnorm ih =>
    intro hdisj
    by_cases hM2 : M ⊓ L₂ = ⊥
    · obtain ⟨m, hmM, hmne, hcent⟩ := ih hM2
      exact ⟨m, hmM, hmne, fun l hl => hcent l (hL₁₂ hl)⟩
    · have hex : ∃ m : N, m ∈ M ⊓ L₂ ∧ m ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hM2
        rw [eq_bot_iff]
        intro x hx
        exact hall x hx
      obtain ⟨m, ⟨hmM, hmL₂⟩, hmne⟩ := hex
      refine ⟨m, hmM, hmne, fun l hl => ?_⟩
      have hcommM : l * m * l⁻¹ * m⁻¹ ∈ M :=
        M.mul_mem (Subgroup.Normal.conj_mem ‹M.Normal› m hmM l) (M.inv_mem hmM)
      have hcommL₁ : l * m * l⁻¹ * m⁻¹ ∈ L₁ := by
        have hconj : m * l⁻¹ * m⁻¹ ∈ L₁ := by
          have hl1 : (⟨l⁻¹, hL₁₂ (L₁.inv_mem hl)⟩ : L₂) ∈ L₁.subgroupOf L₂ := L₁.inv_mem hl
          have hc := hnorm.conj_mem ⟨l⁻¹, hL₁₂ (L₁.inv_mem hl)⟩ hl1 ⟨m, hmL₂⟩
          simpa [Subgroup.mem_subgroupOf] using hc
        have hmul : l * (m * l⁻¹ * m⁻¹) ∈ L₁ := L₁.mul_mem hl hconj
        have heq : l * m * l⁻¹ * m⁻¹ = l * (m * l⁻¹ * m⁻¹) := by group
        rwa [heq]
      have hcomm1 : l * m * l⁻¹ * m⁻¹ = 1 := by
        have hmem : l * m * l⁻¹ * m⁻¹ ∈ M ⊓ L₁ := ⟨hcommM, hcommL₁⟩
        rw [hdisj] at hmem
        exact hmem
      exact mul_inv_eq_one.mp hcomm1

private lemma not_dvd_card_range_of_kill_prime_power
    {H A : Type*} [Group H] [Group A] [Finite H] (φ : H →* A)
    {q : ℕ} (hq : Nat.Prime q)
    (hkill : ∀ h : H, (∃ k : ℕ, h ^ (q ^ k) = 1) → φ h = 1) :
    ¬ q ∣ Nat.card φ.range := by
  intro hdvd
  have : Finite φ.range := Finite.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  let : Fintype φ.range := Fintype.ofFinite φ.range
  have : Fact q.Prime := ⟨hq⟩
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card q hdvd
  obtain ⟨x, hx⟩ := y.2
  have hfin : IsOfFinOrder x := isOfFinOrder_of_finite x
  set n : ℕ := orderOf x
  have hn_pos : 0 < n := hfin.orderOf_pos
  set k : ℕ := n.factorization q
  set m : ℕ := n / q ^ k
  have hqk_dvd : q ^ k ∣ n := Nat.ordProj_dvd n q
  have hmul : q ^ k * m = n := Nat.mul_div_cancel' hqk_dvd
  have hcop : Nat.Coprime q m := Nat.coprime_ordCompl hq hn_pos.ne'
  have hpow : (x ^ m) ^ (q ^ k) = 1 := by
    rw [← pow_mul, mul_comm, hmul]
    exact pow_orderOf_eq_one x
  have hφ0 : φ (x ^ m) = 1 := hkill (x ^ m) ⟨k, hpow⟩
  have hym : y ^ m = 1 := by
    apply Subtype.ext
    change (y : A) ^ m = 1
    rw [← hx, ← map_pow, hφ0]
  have hq_dvd_m : q ∣ m := by
    rw [← hy]
    exact orderOf_dvd_of_pow_eq_one hym
  have hq_dvd_gcd : q ∣ Nat.gcd q m := Nat.dvd_gcd dvd_rfl hq_dvd_m
  rw [hcop.gcd_eq_one] at hq_dvd_gcd
  exact hq.not_dvd_one hq_dvd_gcd

/-- §13.1 (Theorem L): for a minimal `H`-invariant subgroup `M ≤ N` normal in `N` with `M ⊓ K = ⊥`,
subnormal `K ◁◁ N` (`K ⊴ H`) acts trivially on `M`; and for prime `p`, `ThmLLayerActionCond p φ`
forces odd image order for odd `p`, coprime-to-6 image order for `p > 3`, and order dividing `3`
on 3-elements for `p = 2`. -/
theorem thm_13_1_subnormal_trivial_action_and_layer_order :
    (∀ (G : Type) [Group G] [Finite G] (N H K M : Subgroup G),
      K ≤ H → K ≤ N → (K.subgroupOf H).Normal → IsSubnormal (K.subgroupOf N) →
      M ≤ N → (∀ h ∈ H, ∀ m ∈ M, h * m * h⁻¹ ∈ M) →
      (∀ n ∈ N, ∀ m ∈ M, n * m * n⁻¹ ∈ M) →
      (∀ S : Subgroup G, S ≤ M → (∀ h ∈ H, ∀ s ∈ S, h * s * h⁻¹ ∈ S) → S = ⊥ ∨ S = M) →
      M ⊓ K = ⊥ →
      ∀ k ∈ K, ∀ m ∈ M, k * m * k⁻¹ = m) ∧
    (∀ (H A : Type) [Group H] [Group A] [Finite H] (p : ℕ), Nat.Prime p →
      ∀ (φ : H →* A), ThmLLayerActionCond p φ →
      (Odd p → Odd (Nat.card φ.range)) ∧
      (3 < p → Nat.Coprime (Nat.card φ.range) 6) ∧
      (p = 2 → ∀ h : H, (∃ k : ℕ, h ^ (3 ^ k) = 1) → (φ h) ^ 3 = 1)) := by
  refine ⟨?_, ?_⟩
  · intro G _ _ N H K M hKH hKN hKnormH hKsubN hMN hMH hMNnorm hMsimp hdisj
    by_cases hMbot : M = ⊥
    · intro k _ m hm
      rw [hMbot] at hm
      rw [Subgroup.mem_bot.mp hm]
      group
    · let C : Subgroup G :=
        { carrier := {m : G | m ∈ M ∧ ∀ k ∈ K, k * m * k⁻¹ = m}
          one_mem' := ⟨M.one_mem, fun k _ => by group⟩
          mul_mem' := fun {a b} ⟨haM, haC⟩ ⟨hbM, hbC⟩ =>
            ⟨M.mul_mem haM hbM, fun k hk => by
              calc
                k * (a * b) * k⁻¹ = (k * a * k⁻¹) * (k * b * k⁻¹) := by group
                _ = a * b := by rw [haC k hk, hbC k hk]⟩
          inv_mem' := fun {a} ⟨haM, haC⟩ =>
            ⟨M.inv_mem haM, fun k hk => by
              calc
                k * a⁻¹ * k⁻¹ = (k * a * k⁻¹)⁻¹ := by group
                _ = a⁻¹ := by rw [haC k hk]⟩ }
      have hCM : C ≤ M := fun _ hx => hx.1
      have hCH : ∀ h ∈ H, ∀ s ∈ C, h * s * h⁻¹ ∈ C := by
        intro h hh s ⟨hsM, hsC⟩
        refine ⟨hMH h hh s hsM, fun k hk => ?_⟩
        have hkh : h⁻¹ * k * h ∈ K := by
          have hk' : (⟨k, hKH hk⟩ : H) ∈ K.subgroupOf H := hk
          have hc := hKnormH.conj_mem ⟨k, hKH hk⟩ hk' ⟨h⁻¹, H.inv_mem hh⟩
          simpa [Subgroup.mem_subgroupOf] using hc
        calc
          k * (h * s * h⁻¹) * k⁻¹
              = h * ((h⁻¹ * k * h) * s * (h⁻¹ * k * h)⁻¹) * h⁻¹ := by group
          _ = h * s * h⁻¹ := by rw [hsC (h⁻¹ * k * h) hkh]
      have hMN_norm_inst : (M.subgroupOf N).Normal :=
        ⟨fun ⟨m, hmN⟩ hm ⟨n, hnN⟩ => hMNnorm n hnN m hm⟩
      have hMsub_ne : M.subgroupOf N ≠ ⊥ := by
        intro hbot
        apply hMbot
        rw [eq_bot_iff]
        intro m hm
        have hm' : (⟨m, hMN hm⟩ : N) ∈ M.subgroupOf N := hm
        rw [hbot] at hm'
        exact congrArg Subtype.val hm'
      have hsub_disj : (M.subgroupOf N) ⊓ (K.subgroupOf N) = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hxM, hxK⟩
        apply Subtype.ext
        have hx : (x : G) ∈ M ⊓ K := ⟨hxM, hxK⟩
        rw [hdisj] at hx
        exact hx
      obtain ⟨m, hmM, hmne, hcent⟩ :=
        exists_nontrivial_centralizer_of_subnormal_disjoint hMsub_ne hKsubN hsub_disj
      have hCne : C ≠ ⊥ := by
        intro hCbot
        have hmC : (m : G) ∈ C := ⟨hmM, fun k hk => by
          have hk' : (⟨k, hKN hk⟩ : N) ∈ K.subgroupOf N := hk
          exact congrArg Subtype.val (hcent ⟨k, hKN hk⟩ hk')⟩
        rw [hCbot] at hmC
        exact hmne (Subtype.ext hmC)
      have hCeq : C = M := (hMsimp C hCM hCH).resolve_left hCne
      intro k hk m hm
      rw [← hCeq] at hm
      exact hm.2 k hk
  · intro H A _ _ _ p hp φ hcond
    refine ⟨?_, ?_, ?_⟩
    · intro hodd
      have hndvd2 : ¬ 2 ∣ Nat.card φ.range :=
        not_dvd_card_range_of_kill_prime_power φ Nat.prime_two (hcond.1 hodd)
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact hndvd2
    · intro hp3
      have hodd : Odd p := hp.odd_of_ne_two (by omega)
      have hndvd2 : ¬ 2 ∣ Nat.card φ.range :=
        not_dvd_card_range_of_kill_prime_power φ Nat.prime_two (hcond.1 hodd)
      have hndvd3 : ¬ 3 ∣ Nat.card φ.range :=
        not_dvd_card_range_of_kill_prime_power φ Nat.prime_three (hcond.2.1 hp3)
      have h2 : Nat.Coprime (Nat.card φ.range) 2 :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hndvd2 |>.symm
      have h3 : Nat.Coprime (Nat.card φ.range) 3 :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hndvd3 |>.symm
      exact h2.mul_right h3
    · intro hp2 h h3pow
      rw [← map_pow]
      exact hcond.2.2 hp2 h h3pow

end UniformPotentialModularity
