-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniformPotentialModularity.Core

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

public section

/-!
# Sections 5.3, 5.5 & 11: Eisenstein Units Modulo 3, Supersingular `𝔽₁₁` Curve, and Torus Inversion

Proves `lem_10_1_11_2_eisenstein_units_and_ramified_torus`:
1. All six units of `ℤ[ω]` have norm `1` and inject modulo `3` into `(ZMod 3 × ZMod 3)`.
2. Every Eisenstein integer of norm coprime to `3` admits a unique unit multiplier reducing to
   `(1, 0) mod 3`.
3. Over `𝔽₁₁`, `x³ - x = 0` has `3` roots and `y² = x³ - x` has `11` affine points (trace `0`).
4. For every `n ≥ 1`, `ZMod 3 × ZMod (3 ^ (n - 1))` has cardinality `3 ^ n` and nontrivial
   order-2 negation inversion.
-/

namespace UniformPotentialModularity

private lemma eisensteinMod3_mul_eq (u x : EisensteinInt) :
    eisensteinMod3 (eisensteinMul u x) =
      ((u.re : ZMod 3) * (x.re : ZMod 3) - (u.im : ZMod 3) * (x.im : ZMod 3),
       (u.re : ZMod 3) * (x.im : ZMod 3) + (u.im : ZMod 3) * (x.re : ZMod 3) -
         (u.im : ZMod 3) * (x.im : ZMod 3)) := by
  simp only [eisensteinMod3, eisensteinMul]
  push_cast
  rfl

private lemma eisenstein_mod3_unit_unique (a b : ZMod 3)
    (hnorm : a ^ 2 - a * b + b ^ 2 ≠ 0) :
    ∃! i : Fin 6,
      (((eisensteinUnit i).re : ZMod 3) * a - ((eisensteinUnit i).im : ZMod 3) * b,
       ((eisensteinUnit i).re : ZMod 3) * b + ((eisensteinUnit i).im : ZMod 3) * a -
         ((eisensteinUnit i).im : ZMod 3) * b) = ((1 : ZMod 3), (0 : ZMod 3)) := by
  change ∃ i : Fin 6,
    (((eisensteinUnit i).re : ZMod 3) * a - ((eisensteinUnit i).im : ZMod 3) * b,
     ((eisensteinUnit i).re : ZMod 3) * b + ((eisensteinUnit i).im : ZMod 3) * a -
       ((eisensteinUnit i).im : ZMod 3) * b) = ((1 : ZMod 3), (0 : ZMod 3)) ∧
    ∀ j : Fin 6,
      (((eisensteinUnit j).re : ZMod 3) * a - ((eisensteinUnit j).im : ZMod 3) * b,
       ((eisensteinUnit j).re : ZMod 3) * b + ((eisensteinUnit j).im : ZMod 3) * a -
         ((eisensteinUnit j).im : ZMod 3) * b) = ((1 : ZMod 3), (0 : ZMod 3)) → j = i
  revert a b hnorm
  decide

/-- §5.3, §5.5, §11: six units of `ℤ[ω]` bijecting onto `(ℤ[ω] / (3))ˣ` with unique `1 mod 3`
primary normalization, supersingular curve `y² = x³ - x` over `𝔽₁₁` having `3` roots and `11`
affine points (trace `0`), and cardinality `3^n` plus nontrivial order-2 inversion on the abstract
product group `ZMod 3 × ZMod (3 ^ (n - 1))`. -/
theorem lem_10_1_11_2_eisenstein_units_and_ramified_torus :
    (∀ i : Fin 6, eisensteinNorm (eisensteinUnit i) = 1) ∧
    Function.Injective (fun i : Fin 6 => eisensteinMod3 (eisensteinUnit i)) ∧
    (∀ x : EisensteinInt, ¬ (3 : ℤ) ∣ eisensteinNorm x →
      ∃! i : Fin 6, eisensteinMod3 (eisensteinMul (eisensteinUnit i) x) = (1, 0)) ∧
    (Finset.card (Finset.univ.filter fun x : ZMod 11 => x ^ 3 - x = 0) = 3 ∧
      Finset.card (Finset.univ.filter fun p : ZMod 11 × ZMod 11 => p.2 ^ 2 = p.1 ^ 3 - p.1) = 11) ∧
    (∀ n : ℕ, 1 ≤ n →
      Nat.card (ZMod 3 × ZMod (3 ^ (n - 1))) = 3 ^ n ∧
      (∀ g : ZMod 3 × ZMod (3 ^ (n - 1)), -(-g) = g) ∧
      ∃ g : ZMod 3 × ZMod (3 ^ (n - 1)), -g ≠ g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · change ∀ i j : Fin 6, eisensteinMod3 (eisensteinUnit i) = eisensteinMod3 (eisensteinUnit j) → i = j
    decide
  · intro x hndvd
    have hnorm : ((x.re : ZMod 3) ^ 2 - (x.re : ZMod 3) * (x.im : ZMod 3) +
        (x.im : ZMod 3) ^ 2) ≠ 0 := by
      intro h0
      apply hndvd
      change ((3 : ℕ) : ℤ) ∣ eisensteinNorm x
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [eisensteinNorm] using h0
    simpa only [eisensteinMod3_mul_eq] using
      eisenstein_mod3_unit_unique (x.re : ZMod 3) (x.im : ZMod 3) hnorm
  · exact ⟨by decide, by decide⟩
  · intro n hn
    have hpos : 0 < 3 ^ (n - 1) := by positivity
    have : NeZero (3 ^ (n - 1)) := ⟨Nat.ne_of_gt hpos⟩
    refine ⟨?_, fun g => neg_neg g, ⟨((1 : ZMod 3), (0 : ZMod (3 ^ (n - 1)))), ?_⟩⟩
    · rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, ← pow_succ', Nat.sub_add_cancel hn]
    · intro h
      have h1 : (-(1 : ZMod 3)) = (1 : ZMod 3) := congrArg Prod.fst h
      revert h1
      decide

end UniformPotentialModularity
