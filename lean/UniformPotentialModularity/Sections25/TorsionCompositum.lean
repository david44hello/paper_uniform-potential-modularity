-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniformPotentialModularity.Core
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

public section

/-!
# Subdirect-Product Commutator Solvability, Minimal Frattini Supplement & Orbital Classification (§3.1–3.3)
-/

namespace UniformPotentialModularity

open scoped Pointwise

private lemma isSolvable_of_injective_hom {G H : Type*} [Group G] [Group H] [Group.IsSolvable H]
    (f : G →* H) (hf : Function.Injective f) : Group.IsSolvable G := by
  have : Group.IsSolvable f.range := inferInstance
  let e : G ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

private lemma isSolvable_pi_fin :
    ∀ (k : ℕ) (F : Fin k → Type*) [∀ i, Group (F i)] [∀ i, Group.IsSolvable (F i)],
      Group.IsSolvable (∀ i, F i)
  | 0, F, _, _ => by
    have : Subsingleton (∀ i : Fin 0, F i) := ⟨fun a b => funext fun i => i.elim0⟩
    infer_instance
  | k + 1, F, _, _ => by
    have ih : Group.IsSolvable (∀ i : Fin k, F i.succ) :=
      isSolvable_pi_fin k (fun i => F i.succ)
    have hprod : Group.IsSolvable (F 0 × (∀ i : Fin k, F i.succ)) := inferInstance
    let e : (∀ i : Fin (k + 1), F i) →* F 0 × (∀ i : Fin k, F i.succ) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have he_inj : Function.Injective e := by
      intro f g hfg
      funext i
      refine Fin.cases ?_ ?_ i
      · exact congrArg Prod.fst hfg
      · intro j; exact congrFun (congrArg Prod.snd hfg) j
    exact isSolvable_of_injective_hom e he_inj

/-- §3.1: Subdirect-product commutator solvability of `G / N` from solvability of each
`G / (N ⊔ ker π_i)` with `⋂ ker π_i = ⊥`. -/
private lemma subdirect_quotient_solvable {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal]
    {k : ℕ} (Q : Fin k → Type) [∀ i, Group (Q i)] (π : ∀ i, G →* Q i)
    (hker : (⨅ i, (π i).ker) = ⊥)
    (hsolv : ∀ i, Group.IsSolvable (G ⧸ (N ⊔ (π i).ker))) :
    Group.IsSolvable (G ⧸ N) := by
  let U : Subgroup G := ⨅ i, (N ⊔ (π i).ker)
  have hU_norm : U.Normal := Subgroup.normal_iInf_normal (fun i => inferInstance)
  have hNU : N ≤ U := le_iInf fun i => le_sup_left
  -- Step 1: `G ⧸ U` embeds into `∀ i, G ⧸ (N ⊔ ker π_i)`, hence is solvable.
  let emb : G ⧸ U →* ∀ i, G ⧸ (N ⊔ (π i).ker) :=
    QuotientGroup.lift U (MonoidHom.pi fun i => QuotientGroup.mk' (N ⊔ (π i).ker)) (by
      intro g hg
      ext i
      show (QuotientGroup.mk g : G ⧸ (N ⊔ (π i).ker)) = 1
      exact (QuotientGroup.eq_one_iff g).mpr (Subgroup.mem_iInf.mp hg i))
  have hemb_inj : Function.Injective emb := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
    rw [Subgroup.mem_iInf]
    intro i
    have hi : emb (QuotientGroup.mk g) i = 1 := congrFun hq i
    exact (QuotientGroup.eq_one_iff g).mp hi
  have hpi_solv : Group.IsSolvable (∀ i, G ⧸ (N ⊔ (π i).ker)) := isSolvable_pi_fin k _
  have hGU_solv : Group.IsSolvable (G ⧸ U) := isSolvable_of_injective_hom emb hemb_inj
  -- Step 2: `U ⧸ (N.subgroupOf U)` is nilpotent of class `≤ k` via the left-nested commutator.
  let N' : Subgroup U := N.subgroupOf U
  have hN'_norm : N'.Normal := Subgroup.Normal.subgroupOf inferInstance U
  have hfac : ∀ (i : Fin k) (u : U), ∃ (n : G) (x : G), n ∈ N ∧ x ∈ (π i).ker ∧ u.1 = n * x := by
    intro i u
    have hu : u.1 ∈ (N ⊔ (π i).ker : Subgroup G) := Subgroup.mem_iInf.mp u.2 i
    have hu' : u.1 ∈ ((N ⊔ (π i).ker : Subgroup G) : Set G) := hu
    rw [Subgroup.mul_normal N (π i).ker] at hu'
    rcases hu' with ⟨n, hn, x, hx, hnx⟩
    exact ⟨n, x, hn, hx, hnx.symm⟩
  let K : ℕ → Subgroup U := fun m =>
    { carrier := { u : U | ∀ (j : Fin k), j.1 < m → u.1 ∈ (π j).ker }
      one_mem' := fun j _ => (π j).ker.one_mem
      mul_mem' := fun hu hv j hj => (π j).ker.mul_mem (hu j hj) (hv j hj)
      inv_mem' := fun hu j hj => (π j).ker.inv_mem (hu j hj) }
  have hlcs : ∀ m : ℕ, m ≤ k →
      (⊤ : Subgroup (U ⧸ N')).lowerCentralSeries m ≤ (K m).map (QuotientGroup.mk' N') := by
    intro m hm
    induction m with
    | zero =>
      rw [Subgroup.lowerCentralSeries_zero]
      intro q _
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨u, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩
    | succ m ih =>
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      have ihm := ih (Nat.le_of_lt hm_lt)
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      intro a ha b _
      rcases ihm ha with ⟨u₁, hu₁, rfl⟩
      obtain ⟨u₂, rfl⟩ := QuotientGroup.mk_surjective b
      rcases hfac ⟨m, hm_lt⟩ u₂ with ⟨n, x, hnN, hxker, hu2eq⟩
      have hxU : x ∈ U := by
        have h1 : n⁻¹ * u₂.1 ∈ U := U.mul_mem (U.inv_mem (hNU hnN)) u₂.2
        simpa [hu2eq, mul_assoc] using h1
      have hmk_eq : (QuotientGroup.mk u₂ : U ⧸ N') = QuotientGroup.mk ⟨x, hxU⟩ := by
        rw [QuotientGroup.eq]
        change u₂.1⁻¹ * x ∈ N
        have : u₂.1⁻¹ * x = x⁻¹ * n⁻¹ * x := by
          rw [hu2eq]; group
        rw [this]
        have h1 : x⁻¹ * n⁻¹ * (x⁻¹)⁻¹ ∈ N :=
          (inferInstance : N.Normal).conj_mem n⁻¹ (N.inv_mem hnN) x⁻¹
        simpa using h1
      rw [hmk_eq]
      refine ⟨u₁ * ⟨x, hxU⟩ * u₁⁻¹ * ⟨x, hxU⟩⁻¹, ?_, ?_⟩
      · intro j hj
        change u₁.1 * x * u₁.1⁻¹ * x⁻¹ ∈ (π j).ker
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
        · have hu1j : u₁.1 ∈ (π j).ker := hu₁ j hjlt
          have hconj : x * u₁.1⁻¹ * x⁻¹ ∈ (π j).ker :=
            (MonoidHom.normal_ker (π j)).conj_mem _ ((π j).ker.inv_mem hu1j) x
          have hmul := (π j).ker.mul_mem hu1j hconj
          simpa [mul_assoc] using hmul
        · have hjeq' : j = ⟨m, hm_lt⟩ := Fin.ext hjeq
          subst hjeq'
          have hconj : u₁.1 * x * u₁.1⁻¹ ∈ (π ⟨m, hm_lt⟩).ker :=
            (MonoidHom.normal_ker (π ⟨m, hm_lt⟩)).conj_mem _ hxker u₁.1
          exact (π ⟨m, hm_lt⟩).ker.mul_mem hconj ((π ⟨m, hm_lt⟩).ker.inv_mem hxker)
      · change QuotientGroup.mk' N' (u₁ * ⟨x, hxU⟩ * u₁⁻¹ * ⟨x, hxU⟩⁻¹) =
          QuotientGroup.mk u₁ * QuotientGroup.mk ⟨x, hxU⟩ *
            (QuotientGroup.mk u₁)⁻¹ * (QuotientGroup.mk ⟨x, hxU⟩)⁻¹
        simp [map_mul, map_inv]
  have hlcs_k : (⊤ : Subgroup (U ⧸ N')).lowerCentralSeries k = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rcases hlcs k le_rfl hq with ⟨u, hu, rfl⟩
    have hu_ker : u.1 ∈ ⨅ i, (π i).ker := Subgroup.mem_iInf.mpr fun j => hu j j.2
    rw [hker, Subgroup.mem_bot] at hu_ker
    have hu1 : u = 1 := Subtype.ext hu_ker
    rw [hu1, map_one]
    exact Subgroup.one_mem _
  have hUN_nilp : Group.IsNilpotent (U ⧸ N') := by
    have htop : Group.IsNilpotent (⊤ : Subgroup (U ⧸ N')) :=
      (Subgroup.isNilpotent_iff_lowerCentralSeries (S := (⊤ : Subgroup (U ⧸ N')))).mpr ⟨k, hlcs_k⟩
    exact Group.isNilpotent_top.mp htop
  have hUN_solv : Group.IsSolvable (U ⧸ N') := inferInstance
  -- Step 3: Exact sequence `1 → U/N → G/N → G/U → 1` gives `IsSolvable (G ⧸ N)`.
  let qmap : G ⧸ N →* G ⧸ U := QuotientGroup.map N U (MonoidHom.id G) (by simpa using hNU)
  have hqker_solv : Group.IsSolvable qmap.ker := by
    let iso : U ⧸ N' →* qmap.ker :=
      QuotientGroup.lift N'
        { toFun := fun u => ⟨QuotientGroup.mk u.1, by
            change (QuotientGroup.mk u.1 : G ⧸ U) = 1
            exact (QuotientGroup.eq_one_iff u.1).mpr u.2⟩
          map_one' := Subtype.ext (by change (QuotientGroup.mk 1 : G ⧸ N) = 1; simp)
          map_mul' := fun a b => Subtype.ext (by
            change (QuotientGroup.mk (a.1 * b.1) : G ⧸ N) = QuotientGroup.mk a.1 * QuotientGroup.mk b.1
            rfl) }
        (fun u hu => Subtype.ext ((QuotientGroup.eq_one_iff u.1).mpr hu))
    have hiso_surj : Function.Surjective iso := by
      rintro ⟨q, hq⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hgU : g ∈ U := (QuotientGroup.eq_one_iff g).mp hq
      exact ⟨QuotientGroup.mk ⟨g, hgU⟩, rfl⟩
    exact Group.isSolvable_of_surjective hiso_surj
  have hquot_solv : Group.IsSolvable ((G ⧸ N) ⧸ qmap.ker) :=
    isSolvable_of_injective_hom (QuotientGroup.kerLift qmap) (QuotientGroup.kerLift_injective qmap)
  exact (Group.isSolvable_iff_subgroup_quotient qmap.ker).mpr ⟨hqker_solv, hquot_solv⟩

/-- §3.2: Minimal Frattini supplement `S` (`S ⊔ P = ⊤`, `G / P` solvable) is solvable. -/
private lemma minimal_frattini_supplement_solvable {G : Type} [Group G] [Finite G]
    (P : Subgroup G) [P.Normal] [Group.IsSolvable (G ⧸ P)]
    (S : Subgroup G) (hSP : S ⊔ P = ⊤) (hmin : ∀ T : Subgroup G, T < S → T ⊔ P ≠ ⊤) :
    Group.IsSolvable S := by
  let N : Subgroup S := P.subgroupOf S
  have hN_norm : N.Normal := Subgroup.Normal.subgroupOf inferInstance S
  -- Step 1: `S ⧸ N` embeds into `G ⧸ P`, hence is solvable.
  let emb : S ⧸ N →* G ⧸ P :=
    QuotientGroup.lift N ((QuotientGroup.mk' P).comp S.subtype)
      (fun s hs => (QuotientGroup.eq_one_iff s.1).mpr hs)
  have hemb_inj : Function.Injective emb := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
    rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
    exact (QuotientGroup.eq_one_iff s.1).mp hq
  have hSN_solv : Group.IsSolvable (S ⧸ N) := isSolvable_of_injective_hom emb hemb_inj
  -- Step 2: Every Sylow `p`-subgroup of `N` is normal in `N` (Frattini argument + minimality of `S`).
  have hsylow_norm : ∀ {p : ℕ} [Fact p.Prime] (Q : Sylow p N), (Q : Subgroup N).Normal := by
    intro p _ Q
    let Q_S : Subgroup S := (Q : Subgroup N).map N.subtype
    let T_S : Subgroup S := Subgroup.normalizer (Q_S : Set S)
    have hNT : N ⊔ T_S = ⊤ := by
      rw [eq_top_iff]
      intro s _
      let conjN : N ≃* N :=
        { toFun := fun n => ⟨s * n.1 * s⁻¹, hN_norm.conj_mem n.1 n.2 s⟩
          invFun := fun n => ⟨s⁻¹ * n.1 * s, by simpa using hN_norm.conj_mem n.1 n.2 s⁻¹⟩
          left_inv := fun n => Subtype.ext (by group)
          right_inv := fun n => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by
            change s * (a.1 * b.1) * s⁻¹ = (s * a.1 * s⁻¹) * (s * b.1 * s⁻¹)
            group) }
      let Q' : Sylow p N := conjN • Q
      rcases MulAction.exists_smul_eq N Q Q' with ⟨n, hn⟩
      have hsub_eq : (Q : Subgroup N).map (MulAut.conj n).toMonoidHom =
          (Q : Subgroup N).map conjN.toMonoidHom := by
        have h1 : ((n • Q : Sylow p N) : Subgroup N) = ((Q' : Sylow p N) : Subgroup N) :=
          congrArg (fun P : Sylow p N => (P : Subgroup N)) hn
        rw [Sylow.smul_def, Sylow.pointwise_smul_def, Sylow.pointwise_smul_def,
          Subgroup.pointwise_smul_def, Subgroup.pointwise_smul_def] at h1
        exact h1
      have hmemT : (n : S)⁻¹ * s ∈ T_S := by
        rw [Subgroup.mem_normalizer_iff]
        intro x
        constructor
        · rintro ⟨q, hqQ, rfl⟩
          have hq' : conjN q ∈ (Q : Subgroup N).map (MulAut.conj n).toMonoidHom := by
            rw [hsub_eq]; exact ⟨q, hqQ, rfl⟩
          rcases hq' with ⟨q₀, hq₀Q, hq₀eq⟩
          have hval : (n : S)⁻¹ * s * q.1 * ((n : S)⁻¹ * s)⁻¹ = q₀.1 := by
            have h2 := congrArg (fun a : N => (a : S)) hq₀eq
            change (n : S) * q₀.1 * (n : S)⁻¹ = s * q.1 * s⁻¹ at h2
            calc (n : S)⁻¹ * s * q.1 * ((n : S)⁻¹ * s)⁻¹
                = (n : S)⁻¹ * (s * q.1 * s⁻¹) * (n : S) := by group
              _ = (n : S)⁻¹ * ((n : S) * q₀.1 * (n : S)⁻¹) * (n : S) := by rw [← h2]
              _ = q₀.1 := by group
          exact ⟨q₀, hq₀Q, hval.symm⟩
        · rintro ⟨q₀, hq₀Q, hq₀eq⟩
          have h1 : MulAut.conj n q₀ ∈ (Q : Subgroup N).map conjN.toMonoidHom := by
            rw [← hsub_eq]; exact ⟨q₀, hq₀Q, rfl⟩
          rcases h1 with ⟨q, hqQ, hqeq⟩
          have h2 := congrArg (fun a : N => (a : S)) hqeq
          change s * q.1 * s⁻¹ = (n : S) * q₀.1 * (n : S)⁻¹ at h2
          have hx_eq : x = q.1 := by
            have h3 : (n : S)⁻¹ * s * x * ((n : S)⁻¹ * s)⁻¹ = q₀.1 := hq₀eq.symm
            calc x = s⁻¹ * (n : S) * ((n : S)⁻¹ * s * x * ((n : S)⁻¹ * s)⁻¹) *
                      (n : S)⁻¹ * s := by group
              _ = s⁻¹ * ((n : S) * q₀.1 * (n : S)⁻¹) * s := by rw [h3]; group
              _ = s⁻¹ * (s * q.1 * s⁻¹) * s := by rw [← h2]
              _ = q.1 := by group
          exact ⟨q, hqQ, hx_eq.symm⟩
      have hs_eq : s = (n : S) * ((n : S)⁻¹ * s) := by group
      rw [hs_eq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left n.2) (Subgroup.mem_sup_right hmemT)
    let T : Subgroup G := T_S.map S.subtype
    have hTS : T ≤ S := Subgroup.map_subtype_le T_S
    have hTP : T ⊔ P = ⊤ := by
      rw [eq_top_iff, ← hSP]
      refine sup_le ?_ le_sup_right
      intro g hgS
      have hmem : (⟨g, hgS⟩ : S) ∈ ((N ⊔ T_S : Subgroup S) : Set S) := by
        rw [hNT]; exact Subgroup.mem_top _
      rw [Subgroup.normal_mul N T_S] at hmem
      rcases hmem with ⟨a, haN, b, hbT, hab⟩
      have hgeq : g = a.1 * b.1 := (congrArg Subtype.val hab).symm
      rw [hgeq]
      have haP : a.1 ∈ P := haN
      have hbTG : b.1 ∈ T := ⟨b, hbT, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right haP) (Subgroup.mem_sup_left hbTG)
    have hTeqS : T = S := by
      by_contra hne
      exact hmin T (lt_of_le_of_ne hTS hne) hTP
    have hTS_top : T_S = ⊤ := by
      rw [eq_top_iff]
      intro s _
      have hsT : s.1 ∈ T := hTeqS.symm ▸ s.2
      rcases hsT with ⟨t, ht, hts⟩
      have : t = s := Subtype.ext hts
      rwa [← this]
    refine ⟨fun q hqQ n => ?_⟩
    have hnT : (n : S) ∈ T_S := hTS_top.symm ▸ Subgroup.mem_top _
    have hmem : (n : S) * q.1 * (n : S)⁻¹ ∈ Q_S :=
      (Subgroup.mem_normalizer_iff.mp hnT q.1).mp ⟨q, hqQ, rfl⟩
    rcases hmem with ⟨q', hq'Q, hq'eq⟩
    have : n * q * n⁻¹ = q' := Subtype.ext hq'eq.symm
    rwa [this]
  have hN_nilp : Group.IsNilpotent N :=
    Group.isNilpotent_of_product_of_sylow_group
      (Sylow.directProductOfNormal fun {p _ Q} => hsylow_norm Q)
  have hN_solv : Group.IsSolvable N := inferInstance
  exact (Group.isSolvable_iff_subgroup_quotient N).mpr ⟨hN_solv, hSN_solv⟩

/-- §3.1 Eq. (3.1): Exact 3-term orbital reciprocal classification. -/
private lemma orbital_reciprocal_classification (n e₁ e₂ e₃ : ℕ)
    (hn : 2 ≤ n) (he₁ : 2 ≤ e₁) (h12 : e₁ ≤ e₂) (h23 : e₂ ≤ e₃)
    (heq : (1 - (e₁ : ℚ)⁻¹) + (1 - (e₂ : ℚ)⁻¹) + (1 - (e₃ : ℚ)⁻¹) = 2 - 2 / (n : ℚ)) :
    (e₁ = 2 ∧ e₂ = 2 ∧ n = 2 * e₃) ∨
    (e₁ = 2 ∧ e₂ = 3 ∧ e₃ = 3 ∧ n = 12) ∨
    (e₁ = 2 ∧ e₂ = 3 ∧ e₃ = 4 ∧ n = 24) ∨
    (e₁ = 2 ∧ e₂ = 3 ∧ e₃ = 5 ∧ n = 60) := by
  have hn0 : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have he30 : (0 : ℚ) < e₃ := by exact_mod_cast (by omega : 0 < e₃)
  have hsum : (e₁ : ℚ)⁻¹ + (e₂ : ℚ)⁻¹ + (e₃ : ℚ)⁻¹ = 1 + 2 / (n : ℚ) := by linarith
  have hgt1 : (1 : ℚ) < (e₁ : ℚ)⁻¹ + (e₂ : ℚ)⁻¹ + (e₃ : ℚ)⁻¹ := by
    rw [hsum]; have : (0 : ℚ) < 2 / n := div_pos (by norm_num) hn0; linarith
  have he1_le2 : e₁ ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have h1 : (e₁ : ℚ)⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hgt)
    have h2 : (e₂ : ℚ)⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 3 ≤ e₂))
    have h3 : (e₃ : ℚ)⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 3 ≤ e₃))
    linarith
  have he1_eq : e₁ = 2 := by omega
  subst he1_eq
  have hsum2 : (e₂ : ℚ)⁻¹ + (e₃ : ℚ)⁻¹ = 1 / 2 + 2 / (n : ℚ) := by norm_num at hsum; linarith
  have hgt_half : (1 / 2 : ℚ) < (e₂ : ℚ)⁻¹ + (e₃ : ℚ)⁻¹ := by
    rw [hsum2]; have : (0 : ℚ) < 2 / n := div_pos (by norm_num) hn0; linarith
  have he2_le3 : e₂ ≤ 3 := by
    by_contra hgt
    push Not at hgt
    have h2 : (e₂ : ℚ)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hgt)
    have h3 : (e₃ : ℚ)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 4 ≤ e₃))
    linarith
  have he2_cases : e₂ = 2 ∨ e₂ = 3 := by omega
  rcases he2_cases with rfl | rfl
  · left
    have h3 : (e₃ : ℚ)⁻¹ = 2 / (n : ℚ) := by norm_num at hsum2; linarith
    have hmul : (n : ℚ) = 2 * (e₃ : ℚ) := by
      field_simp [hn0.ne', he30.ne'] at h3; linarith
    exact ⟨rfl, rfl, by exact_mod_cast hmul⟩
  · right
    have hsum3 : (e₃ : ℚ)⁻¹ = 1 / 6 + 2 / (n : ℚ) := by norm_num at hsum2; linarith
    have hgt_sixth : (1 / 6 : ℚ) < (e₃ : ℚ)⁻¹ := by
      rw [hsum3]; have : (0 : ℚ) < 2 / n := div_pos (by norm_num) hn0; linarith
    have he3_le5 : e₃ ≤ 5 := by
      by_contra hgt
      push Not at hgt
      have h3 : (e₃ : ℚ)⁻¹ ≤ 1 / 6 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hgt)
      linarith
    have he3_cases : e₃ = 3 ∨ e₃ = 4 ∨ e₃ = 5 := by omega
    rcases he3_cases with rfl | rfl | rfl
    · left
      have hn12 : (n : ℚ) = 12 := by field_simp [hn0.ne'] at hsum3; norm_num at hsum3; linarith
      exact ⟨rfl, rfl, rfl, by exact_mod_cast hn12⟩
    · right; left
      have hn24 : (n : ℚ) = 24 := by field_simp [hn0.ne'] at hsum3; norm_num at hsum3; linarith
      exact ⟨rfl, rfl, rfl, by exact_mod_cast hn24⟩
    · right; right
      have hn60 : (n : ℚ) = 60 := by field_simp [hn0.ne'] at hsum3; norm_num at hsum3; linarith
      exact ⟨rfl, rfl, rfl, by exact_mod_cast hn60⟩

/-- §3.1–3.3 (Eq. 3.1): subdirect-product commutator solvability for finite quotients, minimal
Frattini supplement solvability, central-kernel joint avoidance solvability, and exact 3-term
orbital reciprocal classification `(2,2,d)`, `(2,3,3)`, `(2,3,4)`, `(2,3,5)`. -/
theorem thm_3_1_subdirect_solvable_and_frattini_supplement :
    (∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal]
      (k : ℕ) (Q : Fin k → Type) [∀ i, Group (Q i)] (π : ∀ i, G →* Q i),
      (⨅ i, (π i).ker) = ⊥ →
      (∀ i, Group.IsSolvable (G ⧸ (N ⊔ (π i).ker))) →
      Group.IsSolvable (G ⧸ N)) ∧
    (∀ (G : Type) [Group G] [Finite G] (P : Subgroup G) [P.Normal]
      [Group.IsSolvable (G ⧸ P)] (S : Subgroup G),
      S ⊔ P = ⊤ → (∀ T : Subgroup G, T < S → T ⊔ P ≠ ⊤) →
      Group.IsSolvable S) ∧
    (∀ (G : Type) [Group G] (N₁ N₂ : Subgroup G) [N₂.Normal],
      N₁ = ⊤ → (∀ a ∈ N₁, ∀ b ∈ N₂, a * b = b * a) →
      Group.IsSolvable (G ⧸ N₂) →
      N₂ ≤ Subgroup.center G ∧ Group.IsSolvable G) ∧
    (∀ (n e₁ e₂ e₃ : ℕ), 2 ≤ n → 2 ≤ e₁ → e₁ ≤ e₂ → e₂ ≤ e₃ →
      (1 - (e₁ : ℚ)⁻¹) + (1 - (e₂ : ℚ)⁻¹) + (1 - (e₃ : ℚ)⁻¹) = 2 - 2 / (n : ℚ) →
      (e₁ = 2 ∧ e₂ = 2 ∧ n = 2 * e₃) ∨
      (e₁ = 2 ∧ e₂ = 3 ∧ e₃ = 3 ∧ n = 12) ∨
      (e₁ = 2 ∧ e₂ = 3 ∧ e₃ = 4 ∧ n = 24) ∨
      (e₁ = 2 ∧ e₂ = 3 ∧ e₃ = 5 ∧ n = 60)) := by
  refine ⟨fun _ _ _ N _ _ Q _ π hker hsolv => subdirect_quotient_solvable N Q π hker hsolv,
          fun _ _ _ P _ _ S hSP hmin => minimal_frattini_supplement_solvable P S hSP hmin,
          ?_,
          orbital_reciprocal_classification⟩
  · intro G _ N₁ N₂ _ hN1 hcomm hquot
    have hcenter : N₂ ≤ Subgroup.center G := by
      intro b hb
      rw [Subgroup.mem_center_iff]
      intro a
      exact hcomm a (hN1.symm ▸ Subgroup.mem_top a) b hb
    have hN2_solv : Group.IsSolvable N₂ := by
      let _ : CommGroup N₂ :=
        { mul_comm := fun x y => Subtype.ext (hcomm x.1 (hN1.symm ▸ Subgroup.mem_top x.1) y.1 y.2) }
      infer_instance
    exact ⟨hcenter, (Group.isSolvable_iff_subgroup_quotient N₂).mpr ⟨hN2_solv, hquot⟩⟩

end UniformPotentialModularity
