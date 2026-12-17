-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
public import TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet

/-!
# Chebotarev Density and Galois-Tower Splitting Primes

Companion formalization using `TauCeti`'s number-field Chebotarev density theorem
(`NumberField.Chebotarev`) for the auxiliary-prime selection and Galois-tower separation steps of
*Uniform potential modularity of elliptic curves and all symmetric powers over fields of mixed
signature* (§§3, 4.2, 6, 7.1, 15.8, Theorems A–C, E–G).

## Main Results

1. `chebotarev_frobenius_positive_density_and_avoid_finite`: For any finite Galois extension
   `L / K` of number fields, any conjugacy class `C` of `Gal(L/K)`, and any finite exceptional set
   `S` of primes of `𝓞 K`, the Frobenius fibre `frobeniusPrimeSet K L C` has strictly positive
   Dirichlet density `#C / #Gal(L/K) > 0`, and `(frobeniusPrimeSet K L C) \ S` is infinite
   (and carries the exact same Dirichlet density).
2. `chebotarev_split_completely_density_and_avoid_finite`: The primes of `𝓞 K` splitting completely
   in `L` have Dirichlet density `1 / #Gal(L/K) > 0`, and infinitely many completely split primes
   avoid any finite set `S` of ramified/bad primes.
3. `chebotarev_tower_prescribed_frobenius_over_split_subextension`: For any tower of finite Galois
   extensions `K ⊆ M ⊆ L` (`IsScalarTower K M L`, `[IsGalois K M]`, `[IsGalois K L]`), any
   element `σ ∈ Gal(L/K)` lying in `ker(restrictNormalHom M)` (`σ ≠ 1`), and any finite bad set
   `S`, infinitely many primes of `𝓞 K` outside `S` simultaneously split completely in `M`,
   do NOT split completely in `L`, and realize the prescribed Frobenius conjugacy class `[σ]` in
   `Gal(L/K)` (with positive Dirichlet density `#C(σ) / #Gal(L/K)`).
-/

public section

open scoped NumberField symmDiff
open IsDedekindDomain (HeightOneSpectrum)
open NumberField.Chebotarev

namespace UniformPotentialModularityTauCeti

/-- **Chebotarev density with finite bad-prime avoidance.** For any finite Galois extension
`L / K` of number fields, any conjugacy class `C` of `Gal(L/K)`, and any finite set `S` of primes
of `𝓞 K`, the unramified primes with Frobenius class `C` outside `S` have strictly positive
Dirichlet density `#C / #Gal(L/K)` and form an infinite set. -/
theorem chebotarev_frobenius_positive_density_and_avoid_finite
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (C : ConjClasses (L ≃ₐ[K] L))
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    0 < (Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) ∧
    NumberField.Set.HasDirichletDensity (frobeniusPrimeSet K L C \ S)
      ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) ∧
    (frobeniusPrimeSet K L C \ S).Infinite := by
  have hGpos : (0 : ℝ) < (Nat.card (L ≃ₐ[K] L) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hCnonempty : C.carrier.Nonempty := by
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    exact ⟨σ, ConjClasses.mem_carrier_mk⟩
  have : Finite C.carrier := Subtype.finite
  have hCpos : (0 : ℝ) < (Nat.card C.carrier : ℝ) := by
    have hne : Nonempty C.carrier := hCnonempty.to_subtype
    exact Nat.cast_pos.mpr Nat.card_pos
  have hδpos : 0 < (Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) :=
    div_pos hCpos hGpos
  have hsymm : ((frobeniusPrimeSet K L C \ S) ∆ frobeniusPrimeSet K L C).Finite := by
    refine hS.subset ?_
    intro p hp
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · exact absurd hp1.1 hp2
    · by_contra hnot
      exact hp2 ⟨hp1, hnot⟩
  have hdens : NumberField.Set.HasDirichletDensity (frobeniusPrimeSet K L C \ S)
      ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) :=
    (hasDirichletDensity_iff_of_finite_symmDiff_frobeniusPrimeSet hsymm).mpr rfl
  exact ⟨hδpos, hdens, hdens.infinite hδpos.ne'⟩

/-- **Completely split primes avoiding any finite set.** In any finite Galois extension `L / K`
of number fields, the primes of `𝓞 K` splitting completely in `L` outside any finite bad set `S`
have Dirichlet density `1 / #Gal(L/K) > 0` and are infinite. -/
theorem chebotarev_split_completely_density_and_avoid_finite
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    0 < (1 : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) ∧
    NumberField.Set.HasDirichletDensity (frobeniusPrimeSet K L 1 \ S)
      (1 / (Nat.card (L ≃ₐ[K] L) : ℝ)) ∧
    (frobeniusPrimeSet K L 1 \ S).Infinite := by
  have hGpos : (0 : ℝ) < (Nat.card (L ≃ₐ[K] L) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hδpos : 0 < (1 : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) := one_div_pos.mpr hGpos
  have hsymm : ((frobeniusPrimeSet K L 1 \ S) ∆ frobeniusPrimeSet K L 1).Finite := by
    refine hS.subset ?_
    intro p hp
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · exact absurd hp1.1 hp2
    · by_contra hnot
      exact hp2 ⟨hp1, hnot⟩
  have hdens : NumberField.Set.HasDirichletDensity (frobeniusPrimeSet K L 1 \ S)
      (1 / (Nat.card (L ≃ₐ[K] L) : ℝ)) := by
    rw [NumberField.Set.hasDirichletDensity_iff_of_finite_symmDiff hsymm]
    exact hasDirichletDensity_splitCompletely K L
  exact ⟨hδpos, hdens, hdens.infinite hδpos.ne'⟩

/-- **Tower Chebotarev separation with prescribed Frobenius.** Let `K ⊆ M ⊆ L` be a tower of
finite Galois extensions of number fields, let `σ ∈ Gal(L/K)` be a nontrivial element restricting
to the identity on `M` (so `σ ∈ Gal(L/M) \ {1}`), and let `S` be any finite exceptional set of
primes of `𝓞 K`. Then the Frobenius fibre `frobeniusPrimeSet K L (ConjClasses.mk σ) \ S`
is infinite, has strictly positive Dirichlet density `#C(σ) / #Gal(L/K)`, is contained in
`frobeniusPrimeSet K M 1` (every such prime splits completely in `M`), and is disjoint from
`frobeniusPrimeSet K L 1` (none of these primes split completely in `L`). -/
theorem chebotarev_tower_prescribed_frobenius_over_split_subextension
    (K M L : Type*)
    [Field K] [NumberField K] [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    [IsGalois K M] [IsGalois K L]
    (σ : L ≃ₐ[K] L)
    (hσ_ne : σ ≠ 1)
    (hσ_fix : AlgEquiv.restrictNormalHom M σ = 1)
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    frobeniusPrimeSet K L (ConjClasses.mk σ) ⊆ frobeniusPrimeSet K M 1 ∧
    Disjoint (frobeniusPrimeSet K L (ConjClasses.mk σ)) (frobeniusPrimeSet K L 1) ∧
    NumberField.Set.HasDirichletDensity (frobeniusPrimeSet K L (ConjClasses.mk σ) \ S)
      ((Nat.card (ConjClasses.mk σ).carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) ∧
    (frobeniusPrimeSet K L (ConjClasses.mk σ) \ S).Infinite := by
  have hsub : frobeniusPrimeSet K L (ConjClasses.mk σ) ⊆ frobeniusPrimeSet K M 1 := by
    have h1 := frobeniusPrimeSet_subset_map_restrictNormalHom (K := K) (M := M) (L := L)
      (ConjClasses.mk σ)
    have hmap : ConjClasses.map (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) M)
        (ConjClasses.mk σ) = 1 := by
      rw [ConjClasses.map_mk, hσ_fix, ConjClasses.one_eq_mk_one]
    rwa [hmap] at h1
  have hne_class : ConjClasses.mk σ ≠ 1 := by
    intro heq
    rw [ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj] at heq
    exact hσ_ne (isConj_one_right.mp heq.symm)
  have hdisj : Disjoint (frobeniusPrimeSet K L (ConjClasses.mk σ)) (frobeniusPrimeSet K L 1) :=
    disjoint_frobeniusPrimeSet hne_class
  have hcheb := chebotarev_frobenius_positive_density_and_avoid_finite K L (ConjClasses.mk σ) S hS
  exact ⟨hsub, hdisj, hcheb.2.1, hcheb.2.2⟩

end UniformPotentialModularityTauCeti
