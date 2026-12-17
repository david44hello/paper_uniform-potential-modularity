-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniformPotentialModularity.Core
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

public section

/-!
# Inhomogeneous Chebyshev Recurrence, Quartic Relation Q(t), and Remainder Reduction (§5.2, §5.4, §5.6)
-/

namespace UniformPotentialModularity

open scoped BigOperators

private lemma chebPoly_eval {R : Type*} [CommRing R] (u : R) :
    ∀ n : ℕ, (chebPoly (R := R) n).eval u = chebC u n
  | 0 => by simp [chebPoly, chebC]
  | 1 => by simp [chebPoly, chebC]
  | n + 2 => by
    simp only [chebPoly, chebC, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      chebPoly_eval u (n + 1), chebPoly_eval u n]

private lemma cheb_inhomog_recurrence {R : Type} [CommRing R] (u : R) (S : ℕ → R)
    (hinit : ∀ i ≤ 4, S i = chebC u i) :
    ∀ m : ℕ, S m - chebC u m =
      ∑ i ∈ Finset.Icc 5 m, chebC u (m - i) * (S i - u * S (i - 1) + S (i - 2)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ 4
    · have hempty : Finset.Icc 5 m = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, hinit m hm, sub_self]
    · push Not at hm
      have hm2 : 2 ≤ m := by omega
      have hrec_cheb : chebC u m = u * chebC u (m - 1) - chebC u (m - 2) := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        simp [chebC]
      have hstep : S m - chebC u m =
          u * (S (m - 1) - chebC u (m - 1)) - (S (m - 2) - chebC u (m - 2)) +
            (S m - u * S (m - 1) + S (m - 2)) := by
        rw [hrec_cheb]; ring
      rw [hstep, ih (m - 1) (by omega), ih (m - 2) (by omega)]
      have hIcc_m : Finset.Icc 5 m = insert m (Finset.Icc 5 (m - 1)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m ∉ Finset.Icc 5 (m - 1) := by simp; omega
      rw [hIcc_m, Finset.sum_insert hnotmem, Nat.sub_self, chebC, one_mul, add_comm]
      congr 1
      -- Need: u * ∑_{i=5}^{m-1} C_{m-1-i} R_i - ∑_{i=5}^{m-2} C_{m-2-i} R_i = ∑_{i=5}^{m-1} C_{m-i} R_i
      by_cases hm5 : m = 5
      · subst hm5
        have h1 : Finset.Icc 5 4 = ∅ := Finset.Icc_eq_empty (by omega)
        have h2 : Finset.Icc 5 3 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [h1, h2]; simp
      · have hIcc_m1 : Finset.Icc 5 (m - 1) = insert (m - 1) (Finset.Icc 5 (m - 2)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem1 : m - 1 ∉ Finset.Icc 5 (m - 2) := by simp; omega
        rw [hIcc_m1, Finset.sum_insert hnotmem1, Finset.sum_insert hnotmem1,
          Nat.sub_self, show m - (m - 1) = 1 by omega]
        simp only [chebC, one_mul]
        rw [mul_add, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hi_le : i ≤ m - 2 := (Finset.mem_Icc.mp hi).2
        have hsub : m - i = (m - 2 - i) + 2 := by omega
        have hsub1 : m - 1 - i = (m - 2 - i) + 1 := by omega
        rw [hsub, hsub1, chebC]
        ring

/-- §5.2 (Eq. 5.3), §5.4 (Eq. 5.4), §5.6 (Eq. 5.7): inhomogeneous Chebyshev recurrence, exact
3-row evaluation of `quarticQStar`, universal vanishing of `quarticQ` on the ordinary 3-cycle,
inert supersingular, and `p = 3` loci, and monic polynomial remainder reduction modulo `Q`. -/
theorem thm_5_2_5_6_recurrence_and_quartic_vanishing :
    (∀ (R : Type) [CommRing R] (u : R) (S : ℕ → R),
      (∀ i ≤ 4, S i = chebC u i) →
      ∀ m : ℕ, S m - chebC u m =
        ∑ i ∈ Finset.Icc 5 m, chebC u (m - i) * (S i - u * S (i - 1) + S (i - 2))) ∧
    (∀ (R : Type) [CommRing R] (w t : R),
      quarticQStar (1 : R) 2 w t = (t ^ 2 - w ^ 2) * (t ^ 2 - 4 * w ^ 2) ∧
      quarticQStar (-1 : R) 0 w t = t ^ 2 * (t ^ 2 - w ^ 2) ∧
      quarticQStar (1 : R) (-1) w t = t ^ 4 - (6 - w ^ 2) * t ^ 2 + (w ^ 2 - 3) ^ 2) ∧
    (∀ (R : Type) [CommRing R] (ω z zinv w t : R),
      ω ^ 2 + ω + 1 = 0 → z * zinv = 1 → w = z + zinv →
      (t = ω * z + ω ^ 2 * zinv ∨ t = -(ω * z + ω ^ 2 * zinv) ∨
       t = ω ^ 2 * z + ω * zinv ∨ t = -(ω ^ 2 * z + ω * zinv)) →
      quarticQ (1 : R) (-1) 1 1 w t = 0) ∧
    (∀ (R : Type) [CommRing R] (w t : R),
      (w = 0 → t = 0 → quarticQ (1 : R) 2 (-1) (-1) w t = 0 ∧ quarticQ (-1 : R) 0 (-1) (-1) w t = 0) ∧
      (w ^ 2 = 4 → t ^ 2 = 1 → quarticQ (1 : R) (-1) 1 1 w t = 0) ∧
      (w ^ 2 = 4 → t ^ 2 = 4 → quarticQ (1 : R) 2 1 1 w t = 0) ∧
      (w ^ 2 = 4 → t = 0 → quarticQ (-1 : R) 0 1 1 w t = 0) ∧
      ((w ^ 2 = 0 ∨ w ^ 2 = 3) → t ^ 2 = 3 → quarticQ (1 : R) (-1) 1 (-1) w t = 0) ∧
      (w ^ 2 = 3 → t = 0 → quarticQ (1 : R) 2 1 (-1) w t = 0) ∧
      ((w ^ 2 = 1 ∨ w ^ 2 = 4) → t ^ 2 = 1 → quarticQ (1 : R) (-1) 1 1 w t = 0) ∧
      (w = 0 → (t ^ 2 = 0 ∨ t ^ 2 = 4) → quarticQ (-1 : R) 0 (-1) 1 w t = 0) ∧
      (w = 0 → (t ^ 2 = 1 ∨ t ^ 2 = 3) → quarticQ (1 : R) (-1) (-1) 1 w t = 0)) ∧
    (∀ (R : Type) [CommRing R] (Q : Polynomial R), Q.Monic →
      ∀ (u : R) (S : ℕ → R), (∀ i ≤ 4, S i = chebC u i) →
      ∀ m : ℕ, (∀ i ∈ Finset.Icc 5 m, Q.eval u * (S i - u * S (i - 1) + S (i - 2)) = 0) →
      chebC u m = S m -
        ∑ i ∈ Finset.Icc 5 m, (chebPoly (m - i) %ₘ Q).eval u * (S i - u * S (i - 1) + S (i - 2))) := by
  refine ⟨fun R _ u S hinit m => cheb_inhomog_recurrence u S hinit m, ?_, ?_, ?_, ?_⟩
  · intro R _ w t
    refine ⟨?_, ?_, ?_⟩ <;> simp only [quarticQStar] <;> ring
  · intro R _ ω z zinv w t hω hz hw ht
    have hfac : quarticQ (1 : R) (-1) 1 1 w t =
        (t ^ 2 + w * t + (w ^ 2 - 3)) * (t ^ 2 - w * t + (w ^ 2 - 3)) := by
      unfold quarticQ quarticQStar; ring
    rw [hfac, hw]
    have h1 : (ω * z + ω ^ 2 * zinv) ^ 2 + (z + zinv) * (ω * z + ω ^ 2 * zinv) +
        ((z + zinv) ^ 2 - 3) = 0 := by
      linear_combination (z ^ 2 + zinv ^ 2 * (ω ^ 2 - ω + 1) + z * zinv * (2 * ω - 1)) * hω +
        3 * hz
    have h2 : (ω ^ 2 * z + ω * zinv) ^ 2 + (z + zinv) * (ω ^ 2 * z + ω * zinv) +
        ((z + zinv) ^ 2 - 3) = 0 := by
      linear_combination (z ^ 2 * (ω ^ 2 - ω + 1) + zinv ^ 2 + z * zinv * (2 * ω - 1)) * hω +
        3 * hz
    rcases ht with rfl | rfl | rfl | rfl
    · rw [h1, zero_mul]
    · have : (-(ω * z + ω ^ 2 * zinv)) ^ 2 - (z + zinv) * -(ω * z + ω ^ 2 * zinv) +
          ((z + zinv) ^ 2 - 3) = 0 := by linear_combination h1
      rw [this, mul_zero]
    · rw [h2, zero_mul]
    · have : (-(ω ^ 2 * z + ω * zinv)) ^ 2 - (z + zinv) * -(ω ^ 2 * z + ω * zinv) +
          ((z + zinv) ^ 2 - 3) = 0 := by linear_combination h2
      rw [this, mul_zero]
  · intro R _ w t
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hw ht; subst hw; subst ht
      exact ⟨by unfold quarticQ quarticQStar; ring, by unfold quarticQ quarticQStar; ring⟩
    · intro hw ht; unfold quarticQ quarticQStar
      have hrewrite : ∀ a b : R,
          (b ^ 2 - a ^ 2) * (b ^ 2 - 2 * (1 + 1) * a ^ 2) +
            (1 + 1 - -1) * ((2 * a ^ 2 - 2) * b ^ 2 + 3 - 2 * a ^ 2 - a ^ 4) +
            (1 - 1) * (-2 * b ^ 2 + (1 + 1 - -1) * (b ^ 2 - 1)) +
            (1 + 1 + 2 * -1) * (1 - 1) * (b ^ 2 - a ^ 2) =
          (b ^ 2) ^ 2 + (a ^ 2 - 6) * b ^ 2 + (a ^ 2 - 3) ^ 2 := fun _ _ => by ring
      rw [hrewrite, hw, ht]; ring
    · intro hw ht; unfold quarticQ quarticQStar
      have hrewrite : ∀ a b : R,
          (b ^ 2 - a ^ 2) * (b ^ 2 - 2 * (1 + 1) * a ^ 2) +
            (1 + 1 - 2) * ((2 * a ^ 2 - 2) * b ^ 2 + 3 - 2 * a ^ 2 - a ^ 4) +
            (1 - 1) * (-2 * b ^ 2 + (1 + 1 - 2) * (b ^ 2 - 1)) +
            (1 + 1 + 2 * 2) * (1 - 1) * (b ^ 2 - a ^ 2) =
          (b ^ 2 - a ^ 2) * (b ^ 2 - 4 * a ^ 2) := fun _ _ => by ring
      rw [hrewrite, hw, ht]; ring
    · intro hw ht; subst ht; unfold quarticQ quarticQStar; ring
    · intro hw ht; unfold quarticQ quarticQStar
      have hrewrite : ∀ a b : R,
          (b ^ 2 - a ^ 2) * (b ^ 2 - 2 * (1 + 1) * a ^ 2) +
            (1 + 1 - -1) * ((2 * a ^ 2 - 2) * b ^ 2 + 3 - 2 * a ^ 2 - a ^ 4) +
            (1 - 1) * (-2 * b ^ 2 + (1 + 1 - -1) * (b ^ 2 - 1)) +
            (1 + 1 + 2 * -1) * (1 - -1) * (b ^ 2 - a ^ 2) =
          (b ^ 2) ^ 2 + (a ^ 2 - 6) * b ^ 2 + (a ^ 2 - 3) ^ 2 := fun _ _ => by ring
      rw [hrewrite, ht]
      rcases hw with hw | hw <;> rw [hw] <;> ring
    · intro hw ht; subst ht; unfold quarticQ quarticQStar
      have hrewrite : ∀ a : R,
          (0 ^ 2 - a ^ 2) * (0 ^ 2 - 2 * (1 + 1) * a ^ 2) +
            (1 + 1 - 2) * ((2 * a ^ 2 - 2) * 0 ^ 2 + 3 - 2 * a ^ 2 - a ^ 4) +
            (1 - 1) * (-2 * 0 ^ 2 + (1 + 1 - 2) * (0 ^ 2 - 1)) +
            (1 + 1 + 2 * 2) * (1 - -1) * (0 ^ 2 - a ^ 2) =
          4 * a ^ 2 * (a ^ 2 - 3) := fun _ => by ring
      rw [hrewrite, hw]; ring
    · intro hw ht; unfold quarticQ quarticQStar
      have hrewrite : ∀ a b : R,
          (b ^ 2 - a ^ 2) * (b ^ 2 - 2 * (1 + 1) * a ^ 2) +
            (1 + 1 - -1) * ((2 * a ^ 2 - 2) * b ^ 2 + 3 - 2 * a ^ 2 - a ^ 4) +
            (1 - 1) * (-2 * b ^ 2 + (1 + 1 - -1) * (b ^ 2 - 1)) +
            (1 + 1 + 2 * -1) * (1 - 1) * (b ^ 2 - a ^ 2) =
          (b ^ 2) ^ 2 + (a ^ 2 - 6) * b ^ 2 + (a ^ 2 - 3) ^ 2 := fun _ _ => by ring
      rw [hrewrite, ht]
      rcases hw with hw | hw <;> rw [hw] <;> ring
    · intro hw ht; subst hw; unfold quarticQ quarticQStar
      rcases ht with ht | ht
      · linear_combination (t ^ 2 - 4) * ht
      · linear_combination t ^ 2 * ht
    · intro hw ht; subst hw; unfold quarticQ quarticQStar
      rcases ht with ht | ht
      · linear_combination (t ^ 2 - 3) * ht
      · linear_combination (t ^ 2 - 1) * ht
  · intro R _ Q hQ u S hinit m hQR
    have hrec := cheb_inhomog_recurrence u S hinit m
    have hsum :
        ∑ i ∈ Finset.Icc 5 m, chebC u (m - i) * (S i - u * S (i - 1) + S (i - 2)) =
        ∑ i ∈ Finset.Icc 5 m,
          (chebPoly (m - i) %ₘ Q).eval u * (S i - u * S (i - 1) + S (i - 2)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hdiv := Polynomial.modByMonic_add_div (chebPoly (R := R) (m - i)) Q
      have hev : chebC u (m - i) =
          (chebPoly (R := R) (m - i) %ₘ Q).eval u +
            Q.eval u * (chebPoly (R := R) (m - i) /ₘ Q).eval u := by
        calc chebC u (m - i) = (chebPoly (R := R) (m - i)).eval u := (chebPoly_eval u (m - i)).symm
          _ = (chebPoly (R := R) (m - i) %ₘ Q + Q * (chebPoly (R := R) (m - i) /ₘ Q)).eval u := by
              rw [hdiv]
          _ = (chebPoly (R := R) (m - i) %ₘ Q).eval u +
                Q.eval u * (chebPoly (R := R) (m - i) /ₘ Q).eval u := by
              simp [Polynomial.eval_add, Polynomial.eval_mul]
      rw [hev, add_mul]
      have hkill : Q.eval u * (chebPoly (R := R) (m - i) /ₘ Q).eval u *
          (S i - u * S (i - 1) + S (i - 2)) = 0 := by
        calc Q.eval u * (chebPoly (R := R) (m - i) /ₘ Q).eval u * (S i - u * S (i - 1) + S (i - 2))
            = (chebPoly (R := R) (m - i) /ₘ Q).eval u *
                (Q.eval u * (S i - u * S (i - 1) + S (i - 2))) := by ring
          _ = 0 := by rw [hQR i hi, mul_zero]
      rw [hkill, add_zero]
    rw [hsum] at hrec
    linear_combination -hrec

end UniformPotentialModularity
