-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniformPotentialModularity.Core
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

public section

/-!
# Circle Phase Lipschitz Bound and Gaussian Mass Grouping (§2.5, Lemma 2.5)
-/

namespace UniformPotentialModularity

open scoped BigOperators

private lemma norm_exp_real_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at this
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at this
      exact this
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    have hident : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * Real.sin (θ / 2) ^ 2 := by
      rw [hcos, hsin]
      linear_combination 4 * Real.sin (θ / 2) ^ 2 * hsc
    rw [hident]
    have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      have h1 : |Real.sin (θ / 2)| ^ 2 ≤ |θ / 2| ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      simpa [sq_abs] using h1
    rw [sq_abs]
    linarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

/-- §2.5 (Lemma 2.5 Eq. 2.5): circle phase exponential formula and Lipschitz constant `2`,
interval-to-Gaussian majorization `1 ≤ e⁴ e^{-(t/T)²}` on `[T, 2T]`, and discrete symmetric-kernel
unit-interval mass grouping bound. -/
theorem lem_2_5_gaussian_majorization_and_phase_lip :
    (∀ w : ℂ, circlePhase (Complex.exp w) = Complex.exp (2 * Complex.I * (w.im : ℂ))) ∧
    (∀ w w' : ℂ, ‖circlePhase (Complex.exp w) - circlePhase (Complex.exp w')‖ ≤ 2 * ‖w - w'‖) ∧
    (∀ T t : ℝ, 0 < T → T ≤ t → t ≤ 2 * T → 1 ≤ Real.exp 4 * Real.exp (-(t / T) ^ 2)) ∧
    (∀ (N : ℕ) (M : Fin N → ℝ) (w : ℤ → ℝ),
      (∀ i, 0 ≤ M i) → (∀ z, 0 ≤ w z) → (∀ z, w (-z) = w z) →
      ∑ i : Fin N, ∑ j : Fin N, M i * M j * w ((i : ℤ) - (j : ℤ)) ≤
        (∑ i : Fin N, M i ^ 2) * (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w k)) := by
  have hphase : ∀ w : ℂ, circlePhase (Complex.exp w) = Complex.exp (2 * Complex.I * (w.im : ℂ)) := by
    intro w
    unfold circlePhase
    rw [← Complex.exp_conj, ← Complex.exp_sub]
    congr 1
    apply Complex.ext
    · simp
    · simp; ring
  refine ⟨hphase, ?_, ?_, ?_⟩
  · intro w w'
    rw [hphase w, hphase w']
    have hfac : Complex.exp (2 * Complex.I * (w.im : ℂ)) -
        Complex.exp (2 * Complex.I * (w'.im : ℂ)) =
        Complex.exp ((2 * w'.im : ℝ) * Complex.I) *
          (Complex.exp (((2 * (w.im - w'.im) : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    calc ‖Complex.exp (((2 * (w.im - w'.im) : ℝ) : ℂ) * Complex.I) - 1‖
        ≤ |2 * (w.im - w'.im)| := norm_exp_real_mul_I_sub_one_le _
      _ = 2 * |(w - w').im| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.sub_im]
      _ ≤ 2 * ‖w - w'‖ := by
          have := Complex.abs_im_le_norm (w - w')
          linarith
  · intro T t hT hTt ht2T
    rw [← Real.exp_add]
    have hdiv : t / T ≤ 2 := (div_le_iff₀ hT).mpr ht2T
    have hdiv_nn : 0 ≤ t / T := div_nonneg (le_trans hT.le hTt) hT.le
    have hsq : (t / T) ^ 2 ≤ 4 := by nlinarith
    have h0 : 0 ≤ 4 + -(t / T) ^ 2 := by linarith
    simpa using Real.exp_le_exp.mpr h0
  · intro N M w hM hw hwsym
    have hpair : ∀ i j : Fin N,
        M i * M j * w ((i : ℤ) - (j : ℤ)) ≤
          (1 / 2 : ℝ) * M i ^ 2 * w ((i : ℤ) - (j : ℤ)) +
          (1 / 2 : ℝ) * M j ^ 2 * w ((i : ℤ) - (j : ℤ)) := by
      intro i j
      have hsq : 0 ≤ (M i - M j) ^ 2 := sq_nonneg _
      have hw0 : 0 ≤ w ((i : ℤ) - (j : ℤ)) := hw _
      nlinarith
    have hrow : ∀ i : Fin N,
        ∑ j : Fin N, w ((i : ℤ) - (j : ℤ)) ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w k := by
      intro i
      let f : Fin N → ℤ := fun j => (i : ℤ) - (j : ℤ)
      have hinj : Set.InjOn f (Finset.univ : Finset (Fin N)) := by
        intro j₁ _ j₂ _ h
        dsimp [f] at h
        exact Fin.ext (by omega)
      have himg : Finset.image f Finset.univ ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
        rw [Finset.mem_Icc]
        dsimp [f]
        omega
      calc ∑ j : Fin N, w ((i : ℤ) - (j : ℤ))
          = ∑ k ∈ Finset.image f Finset.univ, w k := (Finset.sum_image (fun a ha b hb => hinj ha hb)).symm
        _ ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w k :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun k _ _ => hw k)
    have hstep1 :
        ∑ i : Fin N, ∑ j : Fin N, M i * M j * w ((i : ℤ) - (j : ℤ)) ≤
          ∑ i : Fin N, ∑ j : Fin N,
            ((1 / 2 : ℝ) * M i ^ 2 * w ((i : ℤ) - (j : ℤ)) +
             (1 / 2 : ℝ) * M j ^ 2 * w ((i : ℤ) - (j : ℤ))) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    have hsplit :
        ∑ i : Fin N, ∑ j : Fin N,
          ((1 / 2 : ℝ) * M i ^ 2 * w ((i : ℤ) - (j : ℤ)) +
           (1 / 2 : ℝ) * M j ^ 2 * w ((i : ℤ) - (j : ℤ))) =
          ∑ i : Fin N, M i ^ 2 * ∑ j : Fin N, w ((i : ℤ) - (j : ℤ)) := by
      simp_rw [Finset.sum_add_distrib]
      have h1 : ∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * M i ^ 2 * w ((i : ℤ) - (j : ℤ)) =
          (1 / 2 : ℝ) * ∑ i : Fin N, M i ^ 2 * ∑ j : Fin N, w ((i : ℤ) - (j : ℤ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      have h2 : ∑ i : Fin N, ∑ j : Fin N, (1 / 2 : ℝ) * M j ^ 2 * w ((i : ℤ) - (j : ℤ)) =
          (1 / 2 : ℝ) * ∑ j : Fin N, M j ^ 2 * ∑ i : Fin N, w ((j : ℤ) - (i : ℤ)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        have hs : w ((i : ℤ) - (j : ℤ)) = w ((j : ℤ) - (i : ℤ)) := by
          rw [← hwsym ((j : ℤ) - (i : ℤ))]; congr 1; ring
        rw [hs]; ring
      rw [h1, h2]
      ring
    calc ∑ i : Fin N, ∑ j : Fin N, M i * M j * w ((i : ℤ) - (j : ℤ))
        ≤ ∑ i : Fin N, M i ^ 2 * ∑ j : Fin N, w ((i : ℤ) - (j : ℤ)) := by
          rw [← hsplit]; exact hstep1
      _ ≤ ∑ i : Fin N, M i ^ 2 * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w k :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
      _ = (∑ i : Fin N, M i ^ 2) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w k := by
          rw [Finset.sum_mul]

end UniformPotentialModularity
