-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniformPotentialModularity.Core

import Mathlib.Tactic

public section

/-!
# Sections 15.4–15.5: Central Extensions of `A₅` and Character Averages

Proves `thm_15_4_15_5_a5_central_extension_characters`:
1. All 9 squared-trace conjugacy-class averages for `A₅` and `2.A₅` equal `1` (Eq. 15.5).
2. Both squared-dimension sums (`1²+3²+3²+4²+5²` and `2²+2²+4²+6²`) equal `60`.
3. Bézout extension criterion `gcd(15, 20, 12) = 1` in any commutative group.
4. Elementary degree/rank arithmetic disjunction for `m ≥ 1`.
-/

namespace UniformPotentialModularity

/-- §15.4–15.5 (Eq. 15.5): verification of the 9 numerical `A₅` and `2.A₅` squared-trace class
averages (`= 1`) and both squared-dimension sums (`= 60`), the Bézout extension criterion
`gcd(15, 20, 12) = 1`, and the elementary degree/rank arithmetic disjunction for `m ≥ 1`. -/
theorem thm_15_4_15_5_a5_central_extension_characters :
    (∀ a b : ℝ, a + b = 1 → a * b = -1 →
      a5ClassAvg ![1, 1, 1, 1, 1] = 1 ∧
      a5ClassAvg ![9, 1, 0, a ^ 2, b ^ 2] = 1 ∧
      a5ClassAvg ![9, 1, 0, b ^ 2, a ^ 2] = 1 ∧
      a5ClassAvg ![16, 0, 1, (1 + a) * (1 + b), (1 + b) * (1 + a)] = 1 ∧
      a5ClassAvg ![25, 1, 1, (a ^ 2 - a - 1) ^ 2, (b ^ 2 - b - 1) ^ 2] = 1 ∧
      a5ClassAvg ![4, 0, 1, 1 + a, 1 + b] = 1 ∧
      a5ClassAvg ![4, 0, 1, 1 + b, 1 + a] = 1 ∧
      a5ClassAvg ![16, 0, 1, (1 + a) * (a - 1) ^ 2, (1 + b) * (b - 1) ^ 2] = 1 ∧
      a5ClassAvg ![36, 0, 0, (1 + a) * b ^ 2, (1 + b) * a ^ 2] = 1) ∧
    (1 ^ 2 + 3 ^ 2 + 3 ^ 2 + 4 ^ 2 + 5 ^ 2 = 60 ∧ 2 ^ 2 + 2 ^ 2 + 4 ^ 2 + 6 ^ 2 = 60) ∧
    (∀ (G : Type) [CommGroup G] (H : Subgroup G) (χ : G),
      χ ^ 15 ∈ H → χ ^ 20 ∈ H → χ ^ 12 ∈ H → χ ∈ H) ∧
    (∀ m : ℕ, 1 ≤ m → (3 ≤ m ∧ 3 < m + 1) ∨ ((m = 1 ∨ m = 2) ∧ 2 * (m + 1) ≠ 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab hmul
    have ha2 : a ^ 2 - a - 1 = 0 := by linear_combination a * hab - hmul
    have hb2 : b ^ 2 - b - 1 = 0 := by linear_combination b * hab - hmul
    have hsq : a ^ 2 + b ^ 2 = 3 := by linear_combination (a + b + 1) * hab - 2 * hmul
    have h1ab : (1 + a) * (1 + b) = 1 := by linear_combination hab + hmul
    have ha3 : (1 + a) * (a - 1) ^ 2 = 1 := by
      linear_combination a * ha2
    have hb3 : (1 + b) * (b - 1) ^ 2 = 1 := by
      linear_combination b * hb2
    have hab2 : (1 + a) * b ^ 2 + (1 + b) * a ^ 2 = 2 := by
      linear_combination hsq + (a * b) * hab + hmul
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [a5ClassAvg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · simp only [a5ClassAvg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (1 / 5 : ℝ) * hsq
    · simp only [a5ClassAvg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (1 / 5 : ℝ) * hsq
    · simp only [a5ClassAvg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (2 / 5 : ℝ) * h1ab
    · simp only [a5ClassAvg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [ha2, hb2]; norm_num
    · simp only [a5ClassAvg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (1 / 5 : ℝ) * hab
    · simp only [a5ClassAvg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (1 / 5 : ℝ) * hab
    · simp only [a5ClassAvg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [ha3, hb3]; norm_num
    · simp only [a5ClassAvg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (1 / 5 : ℝ) * hab2
  · norm_num
  · intro G _ H χ h15 h20 h12
    have hcomb : (χ ^ 20) ^ 2 * (χ ^ 15)⁻¹ * ((χ ^ 12) ^ 2)⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem (H.pow_mem h20 2) (H.inv_mem h15)) (H.inv_mem (H.pow_mem h12 2))
    have heq : (χ ^ 20) ^ 2 * (χ ^ 15)⁻¹ * ((χ ^ 12) ^ 2)⁻¹ = χ := by
      have h40 : (χ ^ 20) ^ 2 = χ * χ ^ 15 * (χ ^ 12) ^ 2 := by
        rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
      rw [h40]
      group
    rwa [heq] at hcomb
  · intro m hm
    omega

end UniformPotentialModularity
