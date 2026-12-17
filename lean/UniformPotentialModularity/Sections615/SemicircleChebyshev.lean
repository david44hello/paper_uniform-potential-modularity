-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniformPotentialModularity.Core

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

public section

/-!
# Sections 1.3 & 6.7: Chebyshev Semicircle Orthonormality and Clebsch–Gordan Linearization

Proves `cor_D_chebyshev_semicircle_orthonormality`:
1. Exact semicircle orthonormality on `[-2, 2]` with respect to `√(4 - x²) / (2 π)`.
2. Zero mean for every `m ≥ 1`.
3. Clebsch–Gordan product linearization `C_m(u) C_k(u) = ∑_{j=0}^{min(m,k)} C_{m+k-2j}(u)`.
-/

namespace UniformPotentialModularity

open scoped BigOperators

/-! ### Part 1: Clebsch–Gordan Product Linearization -/

private lemma chebC_mul_of_le {R : Type*} [CommRing R] (u : R) :
    ∀ (k m : ℕ), k ≤ m →
      chebC u m * chebC u k =
        ∑ j ∈ Finset.range (k + 1), chebC u (m + k - 2 * j)
  | 0, m, _ => by
    simp [chebC]
  | 1, m, hm => by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hrec : chebC u (m' + 2) = u * chebC u (m' + 1) - chebC u m' := rfl
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h1 : m' + 1 + 1 - 2 * 0 = m' + 2 := by omega
    have h2 : m' + 1 + 1 - 2 * 1 = m' := by omega
    rw [h1, h2]
    change chebC u (m' + 1) * u = chebC u (m' + 2) + chebC u m'
    linear_combination -hrec
  | k + 2, m, hm => by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
    have hrec_k : chebC u (k + 2) = u * chebC u (k + 1) - chebC u k := rfl
    have hrec_m : chebC u (m' + 2) = u * chebC u (m' + 1) - chebC u m' := rfl
    have hsplit : chebC u (m' + 1) * chebC u (k + 2) =
        chebC u (m' + 2) * chebC u (k + 1) +
        chebC u m' * chebC u (k + 1) -
        chebC u (m' + 1) * chebC u k := by
      linear_combination chebC u (m' + 1) * hrec_k - chebC u (k + 1) * hrec_m
    rw [hsplit]
    rw [chebC_mul_of_le u (k + 1) (m' + 2) (by omega),
      chebC_mul_of_le u (k + 1) m' (by omega),
      chebC_mul_of_le u k (m' + 1) (by omega)]
    rw [Finset.sum_range_succ (fun j => chebC u (m' + (k + 1) - 2 * j)) (k + 1)]
    have hcancel :
        (∑ j ∈ Finset.range (k + 1), chebC u (m' + (k + 1) - 2 * j)) =
        (∑ j ∈ Finset.range (k + 1), chebC u (m' + 1 + k - 2 * j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      omega
    rw [hcancel]
    have hsum1 :
        (∑ j ∈ Finset.range (k + 2), chebC u (m' + 2 + (k + 1) - 2 * j)) =
        (∑ j ∈ Finset.range (k + 2), chebC u (m' + 1 + (k + 2) - 2 * j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      omega
    have hlast : m' + (k + 1) - 2 * (k + 1) = m' + 1 + (k + 2) - 2 * (k + 2) := by omega
    rw [Finset.sum_range_succ (fun j => chebC u (m' + 1 + (k + 2) - 2 * j)) (k + 2)]
    rw [hsum1, hlast]
    ring

private lemma chebC_mul_linearize {R : Type*} [CommRing R] (u : R) (m k : ℕ) :
    chebC u m * chebC u k =
      ∑ j ∈ Finset.range (min m k + 1), chebC u (m + k - 2 * j) := by
  by_cases hkm : k ≤ m
  · rw [min_eq_right hkm]
    exact chebC_mul_of_le u k m hkm
  · have hmk : m ≤ k := Nat.le_of_not_ge hkm
    rw [min_eq_left hmk, mul_comm, chebC_mul_of_le u m k hmk]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    omega

/-! ### Part 2: Trigonometric Evaluation and Semicircle Orthonormality -/

private lemma chebC_two_mul_cos_mul_sin (θ : ℝ) :
    ∀ m : ℕ, chebC (2 * Real.cos θ) m * Real.sin θ = Real.sin (((m + 1 : ℕ) : ℝ) * θ)
  | 0 => by simp [chebC]
  | 1 => by
    simp only [chebC]
    have h2 : (((1 + 1 : ℕ) : ℝ) * θ) = 2 * θ := by push_cast; ring
    rw [h2, Real.sin_two_mul]
    ring
  | m + 2 => by
    have h1 := chebC_two_mul_cos_mul_sin θ (m + 1)
    have h0 := chebC_two_mul_cos_mul_sin θ m
    have hrec : chebC (2 * Real.cos θ) (m + 2) =
        2 * Real.cos θ * chebC (2 * Real.cos θ) (m + 1) - chebC (2 * Real.cos θ) m := rfl
    rw [hrec, sub_mul, mul_assoc, h1, h0]
    have hadd : Real.sin (((m + 2 + 1 : ℕ) : ℝ) * θ) =
        Real.sin (((m + 1 + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
          Real.cos (((m + 1 + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      rw [← Real.sin_add]
      congr 1
      push_cast
      ring
    have hsub : Real.sin (((m + 1 : ℕ) : ℝ) * θ) =
        Real.sin (((m + 1 + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
          Real.cos (((m + 1 + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
      rw [← Real.sin_sub]
      congr 1
      push_cast
      ring
    linarith

private lemma continuous_chebC : ∀ m : ℕ, Continuous (fun x : ℝ => chebC x m)
  | 0 => continuous_const
  | 1 => continuous_id
  | m + 2 => (continuous_id.mul (continuous_chebC (m + 1))).sub (continuous_chebC m)

private lemma integral_cos_int_mul_zero_pi (k : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t) / (k : ℝ))
          (Real.cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t))
          (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ := h1.sin
      have h3 := h2.div_const (k : ℝ)
      rwa [mul_div_cancel_right₀ _ hkR] at h3
    have hint : IntervalIntegrable (fun θ : ℝ => Real.cos ((k : ℝ) * θ))
        MeasureTheory.volume 0 Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    rw [Real.sin_int_mul_pi, mul_zero, Real.sin_zero, zero_div, sub_self]

/-- §1.3 & §6.7: Chebyshev semicircle orthonormality on `[-2, 2]` with respect to
`√(4 - x²) / (2 π)`, zero mean for every `m ≥ 1`, and Clebsch–Gordan product linearization
`C_m(u) C_k(u) = ∑_{j=0}^{min(m,k)} C_{m+k-2j}(u)`. -/
theorem cor_D_chebyshev_semicircle_orthonormality :
    (∀ m n : ℕ,
      ∫ x in (-2 : ℝ)..2, chebC x m * chebC x n * semicircleDensity x =
        if m = n then 1 else 0) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∫ x in (-2 : ℝ)..2, chebC x m * semicircleDensity x = 0) ∧
    (∀ (R : Type) [CommRing R] (u : R) (m k : ℕ),
      chebC u m * chebC u k =
        ∑ j ∈ Finset.range (min m k + 1), chebC u (m + k - 2 * j)) := by
  have hortho : ∀ m n : ℕ,
      ∫ x in (-2 : ℝ)..2, chebC x m * chebC x n * semicircleDensity x =
        if m = n then 1 else 0 := by
    intro m n
    let f : ℝ → ℝ := fun x => chebC x m * chebC x n * semicircleDensity x
    have hf_cont : Continuous f := by
      have hdens : Continuous semicircleDensity :=
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).div_const _
      exact ((continuous_chebC m).mul (continuous_chebC n)).mul hdens
    let g : ℝ → ℝ := fun θ => 2 * Real.cos θ
    let g' : ℝ → ℝ := fun θ => -2 * Real.sin θ
    have hg_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt g (g' θ) θ := by
      intro θ _
      have h := (Real.hasDerivAt_cos θ).const_mul 2
      convert h using 1
      dsimp only [g']
      ring
    have hg'_cont : ContinuousOn g' (Set.uIcc (0 : ℝ) Real.pi) :=
      (continuous_const.mul Real.continuous_sin).continuousOn
    have hcomp :=
      intervalIntegral.integral_comp_mul_deriv' hg_deriv hg'_cont hf_cont.continuousOn
    have hg0 : g 0 = 2 := by simp [g]
    have hgpi : g Real.pi = -2 := by simp [g]
    rw [hg0, hgpi, intervalIntegral.integral_symm (-2 : ℝ) 2] at hcomp
    have hstep1 :
        ∫ x in (-2 : ℝ)..2, f x =
          ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) * (2 * Real.sin θ) := by
      have hneg := congrArg Neg.neg hcomp
      simp only [neg_neg, ← intervalIntegral.integral_neg] at hneg
      rw [← hneg]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      dsimp only [Function.comp_apply, g, g']
      ring
    change ∫ x in (-2 : ℝ)..2, f x = if m = n then 1 else 0
    rw [hstep1]
    have htrig_eq :
        ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) * (2 * Real.sin θ) =
          (1 / Real.pi) *
            ((∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ)) -
             (∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m + n + 2 : ℕ) : ℤ) : ℝ) * θ))) := by
      have hint1 : IntervalIntegrable
          (fun θ : ℝ => Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ))
          MeasureTheory.volume 0 Real.pi :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
      have hint2 : IntervalIntegrable
          (fun θ : ℝ => Real.cos ((((m + n + 2 : ℕ) : ℤ) : ℝ) * θ))
          MeasureTheory.volume 0 Real.pi :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
      rw [← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
      have hsqrt : Real.sqrt (4 - (2 * Real.cos θ) ^ 2) = 2 * Real.sin θ := by
        have h4 : 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 := by
          have hsc := Real.sin_sq_add_cos_sq θ
          nlinarith
        rw [h4, Real.sqrt_sq (by linarith)]
      have hprod :
          f (2 * Real.cos θ) * (2 * Real.sin θ) =
            (2 / Real.pi) *
              ((chebC (2 * Real.cos θ) m * Real.sin θ) *
               (chebC (2 * Real.cos θ) n * Real.sin θ)) := by
        dsimp only [f, semicircleDensity]
        rw [hsqrt]
        field_simp [Real.pi_ne_zero]
      rw [hprod, chebC_two_mul_cos_mul_sin θ m, chebC_two_mul_cos_mul_sin θ n]
      have hcs :
          2 * (Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) =
            Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ) -
            Real.cos ((((m + n + 2 : ℕ) : ℤ) : ℝ) * θ) := by
        have h1 : Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ) =
            Real.cos (((m + 1 : ℕ) : ℝ) * θ - ((n + 1 : ℕ) : ℝ) * θ) := by
          congr 1; push_cast; ring
        have h2 : Real.cos ((((m + n + 2 : ℕ) : ℤ) : ℝ) * θ) =
            Real.cos (((m + 1 : ℕ) : ℝ) * θ + ((n + 1 : ℕ) : ℝ) * θ) := by
          congr 1; push_cast; ring
        rw [h1, h2, Real.cos_sub, Real.cos_add]
        ring
      have hdiv : (2 / Real.pi) *
          (Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) =
          (1 / Real.pi) *
            (2 * (Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ))) := by
        ring
      rw [hdiv, hcs]
    have h_int_mn :
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ) =
          if (m : ℤ) - (n : ℤ) = 0 then Real.pi else 0 := by
      have h := integral_cos_int_mul_zero_pi ((m : ℤ) - (n : ℤ))
      simpa only [Int.cast_sub, Int.cast_natCast] using h
    have h_int_pos :
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m + n + 2 : ℕ) : ℤ) : ℝ) * θ) = 0 := by
      have h := integral_cos_int_mul_zero_pi ((m + n + 2 : ℕ) : ℤ)
      have hpos_ne : ((m + n + 2 : ℕ) : ℤ) ≠ 0 := by omega
      simpa only [hpos_ne, ↓reduceIte] using h
    rw [htrig_eq, h_int_mn, h_int_pos, sub_zero]
    by_cases hmn : m = n
    · subst hmn
      simp [Real.pi_ne_zero]
    · have hdiff : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
      simp [hmn, hdiff]
  refine ⟨hortho, ?_, fun R _ u m k => chebC_mul_linearize u m k⟩
  intro m hm
  have h0 := hortho m 0
  have hm0 : m ≠ 0 := by omega
  simpa [chebC, hm0] using h0

end UniformPotentialModularity
