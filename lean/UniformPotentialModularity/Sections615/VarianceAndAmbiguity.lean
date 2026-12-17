-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniformPotentialModularity.Core

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

public section

/-!
# Sections 8.6 & 9.1–9.2: Variance Expansion, Cauchy–Schwarz Width, and Local Sign Obstruction

Proves `thm_9_1_9_3_variance_cauchy_schwarz_and_local_signs`:
1. Clebsch–Gordan square identity `C_m(u)² = ∑_{j=0}^m C_{2j}(u)` and variance identity `D_m²`.
2. Half-plane width inequalities `1/2 < (1+a)/2 < 1` and `1 < 2σ - a`.
3. Cauchy–Schwarz summability `∑ ‖d_n t_n‖ / q_n^σ < ∞`.
4. Cube-root / prime-to-3 and quadratic / odd root-of-unity uniqueness.
5. For `m ≥ 5` and non-`-1`-power `z ≠ 0`, flipping the extremal pair preserves squares and
   determinant while distinguishing unordered multisets from both `orig` and `-orig`.
-/

namespace UniformPotentialModularity

open scoped BigOperators

private lemma chebC_sq_and_adj_diff {R : Type*} [CommRing R] (u : R) :
    ∀ m : ℕ,
      (chebC u (m + 1) ^ 2 - chebC u m ^ 2 = chebC u (2 * m + 2)) ∧
      (chebC u (m + 2) * chebC u (m + 1) - chebC u (m + 1) * chebC u m = chebC u (2 * m + 3))
  | 0 => by
    constructor <;> simp [chebC] <;> ring
  | m + 1 => by
    obtain ⟨hA, hB⟩ := chebC_sq_and_adj_diff u m
    have hrec1 : chebC u (m + 2) = u * chebC u (m + 1) - chebC u m := rfl
    have hrec2 : chebC u (m + 3) = u * chebC u (m + 2) - chebC u (m + 1) := rfl
    have hA' : chebC u (m + 2) ^ 2 - chebC u (m + 1) ^ 2 = chebC u (2 * (m + 1) + 2) := by
      have hC : chebC u (2 * (m + 1) + 2) =
          u * chebC u (2 * m + 3) - chebC u (2 * m + 2) := rfl
      rw [hC, ← hB, ← hA]
      linear_combination (chebC u (m + 2) - chebC u m) * hrec1
    have hB' : chebC u (m + 3) * chebC u (m + 2) - chebC u (m + 2) * chebC u (m + 1) =
        chebC u (2 * (m + 1) + 3) := by
      have hC : chebC u (2 * (m + 1) + 3) =
          u * chebC u (2 * (m + 1) + 2) - chebC u (2 * m + 3) := rfl
      rw [hC, ← hA', ← hB]
      linear_combination chebC u (m + 2) * hrec2 - chebC u (m + 1) * hrec1
    exact ⟨hA', hB'⟩

private lemma chebC_sq_eq_sum_even {R : Type*} [CommRing R] (u : R) :
    ∀ m : ℕ, chebC u m ^ 2 = ∑ j ∈ Finset.range (m + 1), chebC u (2 * j)
  | 0 => by simp [chebC]
  | m + 1 => by
    rw [Finset.sum_range_succ, ← chebC_sq_eq_sum_even u m]
    have hA := (chebC_sq_and_adj_diff u m).1
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, ← hA]
    ring

/-- §8.6 (local signs), §9.1–9.2 (Eqs. 9.1–9.2): Clebsch–Gordan square & variance identity `D_m²`,
Cauchy–Schwarz half-plane width `b_m = (1 + a)/2` summability, odd + prime-to-3 root-of-unity
uniqueness, and the `m ≥ 5` infinite-order local sign-flip counterexample preserving squares and
determinant while distinguishing unordered multisets from both the original spectrum and its
overall negative. -/
theorem thm_9_1_9_3_variance_cauchy_schwarz_and_local_signs :
    (∀ (R : Type) [CommRing R] (u S_m : R) (m : ℕ),
      chebC u m ^ 2 = ∑ j ∈ Finset.range (m + 1), chebC u (2 * j) ∧
      (S_m - chebC u m) ^ 2 =
        S_m ^ 2 - (∑ j ∈ Finset.range (m + 1), chebC u (2 * j)) -
        2 * chebC u m * (S_m - chebC u m)) ∧
    (∀ (a σ : ℝ), (1 / 2 : ℝ) < a → a < 1 → (1 + a) / 2 < σ →
      (1 / 2 : ℝ) < (1 + a) / 2 ∧ (1 + a) / 2 < 1 ∧ 1 < 2 * σ - a) ∧
    (∀ (a σ : ℝ) (d t : ℕ → ℂ) (q : ℕ → ℝ),
      (∀ n, 0 < q n) →
      Summable (fun n => ‖d n‖ ^ 2 / (q n) ^ a) →
      Summable (fun n => ‖t n‖ ^ 2 / (q n) ^ (2 * σ - a)) →
      Summable (fun n => ‖d n * t n‖ / (q n) ^ σ)) ∧
    (∀ (u : ℂ) (f : ℕ), u ^ 3 = 1 → ¬ 3 ∣ f → u ^ f = 1 → u = 1) ∧
    (∀ (u : ℂ) (n : ℕ), u ^ 2 = 1 → Odd n → u ^ n = 1 → u = 1) ∧
    (∀ (m : ℕ) (z : ℂ), 5 ≤ m → z ≠ 0 →
      (∀ k : ℤ, z ^ k ≠ -1) →
      let orig : Fin (m + 1) → ℂ := fun i => z ^ ((m : ℤ) - 2 * (i.1 : ℤ))
      let flipped : Fin (m + 1) → ℂ := fun i =>
        if i.1 = 0 ∨ i.1 = m then -orig i else orig i
      (∀ i, flipped i ^ 2 = orig i ^ 2) ∧
      (∏ i, flipped i = ∏ i, orig i) ∧
      Multiset.ofList (List.ofFn flipped) ≠ Multiset.ofList (List.ofFn orig) ∧
      Multiset.ofList (List.ofFn flipped) ≠ Multiset.ofList (List.ofFn fun i => -orig i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ u S_m m
    have hsq := chebC_sq_eq_sum_even u m
    refine ⟨hsq, ?_⟩
    rw [← hsq]
    ring
  · intro a σ ha1 ha2 hσ
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro a σ d t q hq hd ht
    have hdom : Summable (fun n => (1 / 2 : ℝ) * (‖d n‖ ^ 2 / (q n) ^ a +
        ‖t n‖ ^ 2 / (q n) ^ (2 * σ - a))) := (hd.add ht).mul_left (1 / 2)
    refine Summable.of_nonneg_of_le (fun n => div_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos (hq n) _).le)
      (fun n => ?_) hdom
    have hqn : 0 < q n := hq n
    set x : ℝ := ‖d n‖ / (q n) ^ (a / 2)
    set y : ℝ := ‖t n‖ / (q n) ^ ((2 * σ - a) / 2)
    have hxy : x * y = ‖d n * t n‖ / (q n) ^ σ := by
      simp only [x, y, norm_mul, div_mul_div_comm]
      congr 1
      rw [← Real.rpow_add hqn]
      congr 1
      ring
    have hx2 : x ^ 2 = ‖d n‖ ^ 2 / (q n) ^ a := by
      simp only [x, div_pow]
      congr 1
      rw [← Real.rpow_natCast ((q n) ^ (a / 2)) 2, ← Real.rpow_mul hqn.le]
      congr 1
      ring
    have hy2 : y ^ 2 = ‖t n‖ ^ 2 / (q n) ^ (2 * σ - a) := by
      simp only [y, div_pow]
      congr 1
      rw [← Real.rpow_natCast ((q n) ^ ((2 * σ - a) / 2)) 2, ← Real.rpow_mul hqn.le]
      congr 1
      ring
    rw [← hxy, ← hx2, ← hy2]
    nlinarith [sq_nonneg (x - y)]
  · intro u f hu3 hndvd huf
    have hmod : f % 3 = 1 ∨ f % 3 = 2 := by omega
    have hdiv : f = 3 * (f / 3) + f % 3 := (Nat.div_add_mod f 3).symm
    have huf' : u ^ (f % 3) = 1 := by
      calc
        u ^ (f % 3) = (u ^ 3) ^ (f / 3) * u ^ (f % 3) := by rw [hu3, one_pow, one_mul]
        _ = u ^ (3 * (f / 3) + f % 3) := by rw [← pow_mul, ← pow_add]
        _ = u ^ f := by rw [← hdiv]
        _ = 1 := huf
    rcases hmod with h1 | h2
    · simpa [h1] using huf'
    · rw [h2] at huf'
      calc
        u = u * u ^ 2 := by rw [huf', mul_one]
        _ = u ^ 3 := by ring
        _ = 1 := hu3
  · intro u n hu2 ⟨k, hk⟩ hun
    rw [hk, pow_add, pow_mul, hu2, one_pow, one_mul, pow_one] at hun
    exact hun
  · intro m z hm hz hneg1 orig flipped
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [flipped]
      split_ifs <;> ring
    · have h0m : (⟨0, by omega⟩ : Fin (m + 1)) ≠ ⟨m, by omega⟩ := by
        intro h
        have := congrArg Fin.val h
        dsimp at this
        omega
      have hfactor : ∀ i : Fin (m + 1),
          flipped i = (if i.1 = 0 ∨ i.1 = m then (-1 : ℂ) else 1) * orig i := by
        intro i
        dsimp only [flipped]
        split_ifs <;> ring
      simp_rw [hfactor, Finset.prod_mul_distrib]
      suffices hsigns : (∏ i : Fin (m + 1), if i.1 = 0 ∨ i.1 = m then (-1 : ℂ) else 1) = 1 by
        rw [hsigns, one_mul]
      have hprod :
          (∏ i : Fin (m + 1), if i.1 = 0 ∨ i.1 = m then (-1 : ℂ) else 1) =
            ∏ i ∈ ({(⟨0, by omega⟩ : Fin (m + 1)), ⟨m, by omega⟩} : Finset (Fin (m + 1))),
              (-1 : ℂ) := by
        rw [← Finset.prod_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
      rw [hprod, Finset.prod_pair h0m]
      norm_num
    · intro heq
      have hmem : flipped ⟨0, by omega⟩ ∈ Multiset.ofList (List.ofFn flipped) :=
        Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨⟨0, by omega⟩, rfl⟩)
      rw [heq] at hmem
      simp only [Multiset.mem_coe, List.mem_ofFn] at hmem
      obtain ⟨i, hi⟩ := hmem
      have hfl0 : flipped ⟨0, by omega⟩ = -z ^ (m : ℤ) := by
        simp [flipped, orig]
      rw [hfl0] at hi
      dsimp only [orig] at hi
      have hpow : z ^ (2 * (i.1 : ℤ)) = -1 := by
        have h1 : z ^ (m : ℤ) = z ^ ((m : ℤ) - 2 * (i.1 : ℤ)) * z ^ (2 * (i.1 : ℤ)) := by
          rw [← zpow_add₀ hz]
          congr 1
          ring
        have h2 : z ^ ((m : ℤ) - 2 * (i.1 : ℤ)) * (z ^ (2 * (i.1 : ℤ)) + 1) = 0 := by
          calc
            z ^ ((m : ℤ) - 2 * (i.1 : ℤ)) * (z ^ (2 * (i.1 : ℤ)) + 1)
                = z ^ ((m : ℤ) - 2 * (i.1 : ℤ)) * z ^ (2 * (i.1 : ℤ)) +
                    z ^ ((m : ℤ) - 2 * (i.1 : ℤ)) := by ring
            _ = z ^ (m : ℤ) + (-z ^ (m : ℤ)) := by rw [← h1, hi]
            _ = 0 := by ring
        have hne : z ^ ((m : ℤ) - 2 * (i.1 : ℤ)) ≠ 0 := zpow_ne_zero _ hz
        have h3 := (mul_eq_zero.mp h2).resolve_left hne
        exact eq_neg_of_add_eq_zero_left h3
      exact hneg1 (2 * (i.1 : ℤ)) hpow
    · intro heq
      have hmem : flipped ⟨1, by omega⟩ ∈ Multiset.ofList (List.ofFn flipped) :=
        Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨⟨1, by omega⟩, rfl⟩)
      rw [heq] at hmem
      simp only [Multiset.mem_coe, List.mem_ofFn] at hmem
      obtain ⟨i, hi⟩ := hmem
      have hfl1 : flipped ⟨1, by omega⟩ = z ^ ((m : ℤ) - 2) := by
        have h10 : (1 : ℕ) ≠ 0 := by omega
        have h1m : (1 : ℕ) ≠ m := by omega
        simp [flipped, orig, h10, h1m]
      rw [hfl1] at hi
      dsimp only [orig] at hi
      have hpow : z ^ (2 * (i.1 : ℤ) - 2) = -1 := by
        have h1 : z ^ ((m : ℤ) - 2) =
            z ^ ((m : ℤ) - 2 * (i.1 : ℤ)) * z ^ (2 * (i.1 : ℤ) - 2) := by
          rw [← zpow_add₀ hz]
          congr 1
          ring
        have h2 : z ^ ((m : ℤ) - 2 * (i.1 : ℤ)) * (z ^ (2 * (i.1 : ℤ) - 2) + 1) = 0 := by
          calc
            z ^ ((m : ℤ) - 2 * (i.1 : ℤ)) * (z ^ (2 * (i.1 : ℤ) - 2) + 1)
                = z ^ ((m : ℤ) - 2 * (i.1 : ℤ)) * z ^ (2 * (i.1 : ℤ) - 2) +
                    z ^ ((m : ℤ) - 2 * (i.1 : ℤ)) := by ring
            _ = z ^ ((m : ℤ) - 2) + z ^ ((m : ℤ) - 2 * (i.1 : ℤ)) := by rw [← h1]
            _ = -z ^ ((m : ℤ) - 2 * (i.1 : ℤ)) + z ^ ((m : ℤ) - 2 * (i.1 : ℤ)) := by rw [← hi]
            _ = 0 := by ring
        have hne : z ^ ((m : ℤ) - 2 * (i.1 : ℤ)) ≠ 0 := zpow_ne_zero _ hz
        have h3 := (mul_eq_zero.mp h2).resolve_left hne
        exact eq_neg_of_add_eq_zero_left h3
      exact hneg1 (2 * (i.1 : ℤ) - 2) hpow

end UniformPotentialModularity
