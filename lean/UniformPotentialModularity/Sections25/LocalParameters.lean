-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniformPotentialModularity.Core
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

public section

/-!
# Local Parameters, Odd-Order Descent, and Path Quadratic Form (§2.1, §2.3, §2.4, §2.6)
-/

namespace UniformPotentialModularity

open scoped BigOperators

private lemma odd_card_involution_unique {G : Type} [CommGroup G] [Finite G]
    (hodd : Odd (Nat.card G)) (δ : G) :
    ∃! ν : G, δ * ν⁻¹ = ν := by
  let _ : Fintype G := Fintype.ofFinite G
  rcases hodd with ⟨k, hk⟩
  refine ⟨δ ^ (k + 1), ?_, ?_⟩
  · have hpow : δ ^ (2 * k + 1) = 1 := by
      rw [← hk, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hmul : δ ^ (k + 1) * δ ^ (k + 1) = δ := by
      calc δ ^ (k + 1) * δ ^ (k + 1) = δ ^ (2 * k + 1) * δ := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
        _ = 1 * δ := by rw [hpow]
        _ = δ := one_mul δ
    exact mul_inv_eq_iff_eq_mul.mpr hmul.symm
  · intro ν hν
    have hsq : ν * ν = δ := (mul_inv_eq_iff_eq_mul.mp hν).symm
    have hsq0 : δ ^ (k + 1) * δ ^ (k + 1) = δ := by
      have hpow : δ ^ (2 * k + 1) = 1 := by rw [← hk, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      calc δ ^ (k + 1) * δ ^ (k + 1) = δ ^ (2 * k + 1) * δ := by
            rw [← pow_add, ← pow_succ]; congr 1; omega
        _ = δ := by rw [hpow, one_mul]
    set g := ν * (δ ^ (k + 1))⁻¹
    have hg2 : g ^ 2 = 1 := by
      rw [sq]
      calc g * g = (ν * ν) * (δ ^ (k + 1) * δ ^ (k + 1))⁻¹ := by
            dsimp [g]; rw [mul_inv_rev]; ac_rfl
        _ = δ * δ⁻¹ := by rw [hsq, hsq0]
        _ = 1 := mul_inv_cancel δ
    have hgcard : g ^ (2 * k + 1) = 1 := by
      rw [← hk, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hg1 : g = 1 := by
      calc g = (g ^ 2) ^ k * g := by rw [hg2, one_pow, one_mul]
        _ = g ^ (2 * k + 1) := by rw [← pow_mul, ← pow_succ]
        _ = 1 := hgcard
    exact mul_inv_eq_one.mp hg1

private lemma pathQuadForm_posdef {n : ℕ} (x : Fin (n + 1) → ℝ) :
    0 ≤ pathQuadForm x ∧ (pathQuadForm x = 0 ↔ ∀ i : Fin (n + 1), x i = 0) := by
  have hnn : 0 ≤ pathQuadForm x := by
    unfold pathQuadForm
    have hsum : 0 ≤ ∑ i : Fin n, (x i.castSucc + x i.succ) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    positivity
  refine ⟨hnn, ⟨?_, ?_⟩⟩
  · intro h0
    unfold pathQuadForm at h0
    have hsum_nn : 0 ≤ ∑ i : Fin n, (x i.castSucc + x i.succ) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hx0_sq : (x 0) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last n))]
    have hsum0 : ∑ i : Fin n, (x i.castSucc + x i.succ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last n))]
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp hx0_sq
    have hadj : ∀ i : Fin n, x i.castSucc + x i.succ = 0 := by
      intro i
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0 i
        (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hterm
    intro i
    induction i using Fin.induction with
    | zero => exact hx0
    | succ j ih =>
      have h := hadj j
      linarith
  · intro hzero
    unfold pathQuadForm
    simp [hzero]

/-- §2.1, §2.3, §2.4 (Lemma 2.4 Eq. 2.4), §2.6 (Eqs. 2.7–2.8): odd-order involution unique fixed
point, odd-order root-exchange uniqueness, strict positive definiteness of the tridiagonal path
quadratic form `pathQuadForm`, strict generic bound unlinkedness, and Tate shift cancellation. -/
theorem lem_2_1_2_6_local_parameters_and_positive_form :
    (∀ (G : Type) [CommGroup G] [Finite G], Odd (Nat.card G) →
      ∀ δ : G, ∃! ν : G, δ * ν⁻¹ = ν) ∧
    (∀ (u v : ℂ) (n : ℕ), Odd n → u ^ n = 1 → u = v → u * v = 1 → u = 1) ∧
    (∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
      0 ≤ pathQuadForm x ∧ (pathQuadForm x = 0 ↔ ∀ i : Fin (n + 1), x i = 0)) ∧
    (∀ (b c : ℝ) (k : ℤ), |b| < (1 / 2 : ℝ) → |c| < (1 / 2 : ℝ) →
      b - c = (k : ℝ) → b = c ∧ k = 0) ∧
    (∀ (t : ℝ) (a : ℕ), (t + ((a : ℝ) - 1) / 2) + (1 - (a : ℝ)) / 2 = t) := by
  refine ⟨fun G _ _ hodd δ => odd_card_involution_unique hodd δ, ?_, ?_, ?_, ?_⟩
  · intro u v n ⟨k, hk⟩ hun huv huv1
    have hu2 : u ^ 2 = 1 := by rw [sq, ← huv1, huv]
    calc u = (u ^ 2) ^ k * u := by rw [hu2, one_pow, one_mul]
      _ = u ^ (2 * k + 1) := by rw [← pow_mul, ← pow_succ]
      _ = u ^ n := by rw [hk]
      _ = 1 := hun
  · intro n x
    exact pathQuadForm_posdef x
  · intro b c k hb hc hbc
    have habs : |(k : ℝ)| < 1 := by
      rw [← hbc]
      calc |b - c| ≤ |b| + |c| := abs_sub b c
        _ < 1 / 2 + 1 / 2 := add_lt_add hb hc
        _ = 1 := by norm_num
    have hk_abs : |k| < 1 := by exact_mod_cast habs
    have hk0 : k = 0 := by
      have h1 : -1 < k ∧ k < 1 := abs_lt.mp hk_abs
      omega
    subst hk0
    simp only [Int.cast_zero] at hbc
    exact ⟨by linarith, rfl⟩
  · intro t a
    ring

end UniformPotentialModularity
