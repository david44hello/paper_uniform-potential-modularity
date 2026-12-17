-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.RepresentationTheory.SU2.Weyl.Integration
public import TauCeti.RepresentationTheory.SU2.Weyl.Orthogonality
public import TauCeti.RepresentationTheory.SU2.Completeness
public import TauCeti.NumberTheory.LSeries.WienerIkehara.Variants
public import TauCeti.NumberTheory.LSeries.ThreeFourOne
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# SU(2) Symmetric-Power Completeness, Weyl Integration, and Wiener–Ikehara Sato–Tate Equidistribution

Companion formalization using `TauCeti` (`SU(2)` representation theory, Weyl integration,
Peter–Weyl character completeness, and the Wiener–Ikehara Tauberian theorem) for the analytic
equidistribution steps of *Uniform potential modularity of elliptic curves and all symmetric powers
over fields of mixed signature* (§1.3, §2.4, §6.7, Corollary D, Theorem M).

## Main Results

1. `su2_character_symPower_real_and_bounded`: For every `d : ℕ` and `g : SU2`, the symmetric-power
   character `(symPower d).character g` is real-valued and satisfies `‖(symPower d).character g‖ ≤ d + 1`.
2. `su2_symPower_weyl_orthonormality_and_completeness`: Bundles `SU(2)` symmetric-power Haar
   orthonormality, Chebyshev `U_d` identification, Weyl integration against `(2π)⁻¹ · 4 sin²θ dθ`,
   and Peter–Weyl completeness of symmetric-power characters in continuous class functions.
3. `su2_equidistribution_of_symPower_moments`: **Weyl / Sato–Tate criterion on `SU(2)`.**
   Any net of normalized nonnegative weighted averages on `SU(2)` whose `Sym^d` character moments
   vanish for every `d ≥ 1` converges on every continuous class function `f : C(SU2, ℂ)` to the
   `SU(2)` Haar / Sato–Tate Weyl integral `(2π)⁻¹ ∫₀^π f(torusExp θ) · 4 sin²θ dθ`.
4. `wiener_ikehara_shift_cancel_real`: Real-valued Wiener–Ikehara shift-and-subtract cancellation
   for bounded coefficients weighted by a nonnegative reference sequence (`∀ n, 0 ≤ w n`) whose
   Dirichlet series `W` converges on `Re s > 1` with `W(s) - κ / (s - 1)` (`κ > 0`) extending
   continuously to `Re s ≥ 1`.
5. `wiener_ikehara_su2_sato_tate_equidistribution`: **One-sequence weighted Wiener–Ikehara
   Sato–Tate equidistribution criterion on `SU(2)`.** Given nonnegative weights `w : ℕ → ℝ`
   (`∀ n, 0 ≤ w n`) whose Dirichlet series `W` converges on `Re s > 1` with `W(s) - κ / (s - 1)`
   (`κ > 0`) extending continuously to `Re s ≥ 1`, and a sequence `g : ℕ → SU2` whose weighted
   `Sym^d` Dirichlet series converges on `Re s > 1` and extends continuously to `Re s ≥ 1` for
   every `d ≥ 1`, the weighted averages `(∑_{1 ≤ n ≤ x} w n * f (g n)) / (∑_{1 ≤ n ≤ x} w n)`
   converge for every continuous class function `f : C(SU2, ℂ)` to the Sato–Tate Weyl integral.
   (Leaves joint relative-class natural-cutoff prime laws and the analytic inputs open.)
-/

public section

open Complex Filter Set Finset MeasureTheory
open scoped Topology
open TauCeti TauCeti.SU2

namespace UniformPotentialModularityTauCeti

/-- On `SU(2)`, every symmetric-power character `(symPower d).character g` is real-valued and
bounded in modulus by `d + 1`. -/
theorem su2_character_symPower_real_and_bounded (d : ℕ) (g : SU2) :
    ((symPower d).character g).im = 0 ∧ ‖(symPower d).character g‖ ≤ (d : ℝ) + 1 := by
  obtain ⟨θ, hθ⟩ := exists_isConj_torusExp g
  obtain ⟨u, hu⟩ := isConj_iff.mp hθ
  have hchar : (symPower d).character g = (symPower d).character (torusExp θ) := by
    have h1 := Representation.char_conj (symPower d) g u
    rw [hu] at h1
    exact h1.symm
  rw [hchar]
  constructor
  · have hneg : (symPower d).character (torusExp θ) = (symPower d).character (torusExp (-θ)) := by
      obtain ⟨v, hv⟩ := isConj_iff.mp (isConj_torusExp_neg θ)
      have h1 := Representation.char_conj (symPower d) (torusExp θ) v
      rw [hv] at h1
      exact h1.symm
    have hconj : (starRingEnd ℂ) ((symPower d).character (torusExp θ)) =
        (symPower d).character (torusExp (-θ)) := by
      rw [character_symPower_torusExp, character_symPower_torusExp, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_sub, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    exact Complex.conj_eq_iff_im.mp (hconj.trans hneg.symm)
  · rw [character_symPower_torusExp]
    calc
      ‖∑ i ∈ Finset.range (d + 1), Complex.exp ((2 * (i : ℂ) - d) * (θ * Complex.I))‖
          ≤ ∑ i ∈ Finset.range (d + 1), ‖Complex.exp ((2 * (i : ℂ) - d) * (θ * Complex.I))‖ :=
            norm_sum_le _ _
      _ = ∑ _i ∈ Finset.range (d + 1), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have harg : (2 * (i : ℂ) - d) * (θ * Complex.I) =
                (((2 * (i : ℝ) - (d : ℝ)) * θ : ℝ) : ℂ) * Complex.I := by
              push_cast
              ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
      _ = (d : ℝ) + 1 := by
            simp [Finset.sum_const, Finset.card_range, Nat.cast_add]

/-- Core `SU(2)` symmetric-power package from `TauCeti`: Haar orthonormality, Chebyshev `U_d`
character identity, Weyl integration formula against `(2π)⁻¹ · 4 sin²θ dθ`, and Peter–Weyl
density of symmetric-power characters in continuous class functions. -/
theorem su2_symPower_weyl_orthonormality_and_completeness :
    (∀ m n : ℕ,
      ∫ g, (symPower m).character g * (starRingEnd ℂ) ((symPower n).character g) ∂haarProb SU2
        = if m = n then 1 else 0) ∧
    (∀ (d : ℕ) (g : SU2),
      (symPower d).character g =
        (Polynomial.Chebyshev.U ℂ d).eval (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) / 2)) ∧
    (∀ {f : SU2 → ℂ}, Continuous f → (∀ u g : SU2, f (u * g * u⁻¹) = f g) →
      ∫ g, f g ∂haarProb SU2 = (1 / (2 * Real.pi) : ℂ) *
        ∫ θ in (0 : ℝ)..Real.pi, f (torusExp θ) * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ)) ∧
    (∀ f : C(SU2, ℂ),
      f ∈ characterSpan.topologicalClosure ↔ ∀ u g : SU2, f (u * g * u⁻¹) = f g) :=
  ⟨integral_character_symPower_mul_conj,
   character_symPower_eq_chebyshevU_eval,
   fun hf hconj => weyl_integration_formula hf hconj,
   fun _ => mem_topologicalClosure_characterSpan_iff⟩

/-- **Weyl / Sato–Tate equidistribution criterion on `SU(2)`.** Let `μ_ι : C(SU2, ℂ) →ₗ[ℂ] ℂ` be
a net of linear functionals along a filter `l` whose operator norm is eventually bounded by a
constant `C ≥ 0` (e.g. `C = 1` for probability averages). If `μ_ι (symPowerCharacter 0) → 1` and
`μ_ι (symPowerCharacter d) → 0` for every `d ≥ 1`, then for every continuous class function
`f : C(SU2, ℂ)`, `μ_ι f` converges to both `∫ g, f g ∂haarProb SU2` and the Sato–Tate Weyl
integral `(2π)⁻¹ ∫₀^π f(torusExp θ) · 4 sin²θ dθ`. -/
theorem su2_equidistribution_of_symPower_moments
    {ι : Type*} {l : Filter ι}
    (μ : ι → C(SU2, ℂ) →ₗ[ℂ] ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ i in l, ∀ f : C(SU2, ℂ), ‖μ i f‖ ≤ C * ‖f‖)
    (h0 : Tendsto (fun i => μ i (symPowerCharacter 0)) l (𝓝 1))
    (hpos : ∀ d : ℕ, 1 ≤ d → Tendsto (fun i => μ i (symPowerCharacter d)) l (𝓝 0))
    (f : C(SU2, ℂ)) (hf : ∀ u g : SU2, f (u * g * u⁻¹) = f g) :
    Tendsto (fun i => μ i f) l (𝓝 (∫ g, f g ∂haarProb SU2)) ∧
    ∫ g, f g ∂haarProb SU2 = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..Real.pi, f (torusExp θ) * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) := by
  have hweyl : ∫ g, f g ∂haarProb SU2 = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..Real.pi, f (torusExp θ) * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) :=
    weyl_integration_formula f.continuous hf
  refine ⟨?_, hweyl⟩
  -- First prove convergence on every `h ∈ characterSpan` via the submodule of convergent functions.
  let convSub : Submodule ℂ C(SU2, ℂ) :=
    { carrier := {h | Tendsto (fun i => μ i h) l (𝓝 (∫ g, h g ∂haarProb SU2))}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, map_zero, ContinuousMap.coe_zero, Pi.zero_apply, integral_zero]
        exact tendsto_const_nhds
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        have hint : ∫ g, (x + y) g ∂haarProb SU2 =
            (∫ g, x g ∂haarProb SU2) + ∫ g, y g ∂haarProb SU2 :=
          integral_add
            (x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (y.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        rw [hint]
        simpa [map_add] using hx.add hy
      smul_mem' := fun a {x} hx => by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        have hint : ∫ g, (a • x) g ∂haarProb SU2 = a * ∫ g, x g ∂haarProb SU2 := by
          simpa [smul_eq_mul] using integral_const_mul a (fun g => x g)
        rw [hint]
        simpa [map_smul, smul_eq_mul] using hx.const_mul a }
  have hspan : ∀ h ∈ characterSpan,
      Tendsto (fun i => μ i h) l (𝓝 (∫ g, h g ∂haarProb SU2)) := by
    have hle : characterSpan ≤ convSub := characterSpan_le_iff.mpr fun d => by
      simp only [convSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      have hint : ∫ g, symPowerCharacter d g ∂haarProb SU2 = if d = 0 then 1 else 0 := by
        simp [symPowerCharacter_apply]
      rw [hint]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simpa using h0
      · simpa [Nat.ne_of_gt hd] using hpos d hd
    exact fun h hh => hle hh
  -- Upgrade from `characterSpan` to its uniform closure (all continuous class functions) via `ε/3`.
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem : f ∈ closure (characterSpan : Set C(SU2, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact mem_topologicalClosure_characterSpan_iff.mpr hf
  have hδpos : 0 < ε / (3 * (C + 1)) := div_pos hε (by positivity)
  obtain ⟨h, hh, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / (3 * (C + 1))) hδpos
  have hnorm_fh : ‖f - h‖ < ε / (3 * (C + 1)) := by
    rwa [← dist_eq_norm]
  have hhtend := Metric.tendsto_nhds.mp (hspan h hh) (ε / 3) (by positivity)
  -- Bound the Haar integral difference `‖∫ f - ∫ h‖ ≤ ‖f - h‖`.
  have hhaar_diff : ‖(∫ g, f g ∂haarProb SU2) - ∫ g, h g ∂haarProb SU2‖ ≤ ‖f - h‖ := by
    have hf_int : Integrable (fun g => f g) (haarProb SU2) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hh_int : Integrable (fun g => h g) (haarProb SU2) :=
      h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hf_int hh_int]
    calc
      ‖∫ g, (f g - h g) ∂haarProb SU2‖
          ≤ ∫ g, ‖f g - h g‖ ∂haarProb SU2 := norm_integral_le_integral_norm _
      _ ≤ ∫ _g, ‖f - h‖ ∂haarProb SU2 := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun g => ?_)
            exact (f - h).norm_coe_le_norm g
      _ = ‖f - h‖ := by simp [MeasureTheory.integral_const]
  filter_upwards [hbound, hhtend] with i hbi hhi
  rw [dist_eq_norm] at hhi ⊢
  have h1 : ‖μ i f - μ i h‖ ≤ C * ‖f - h‖ := by
    rw [← map_sub]
    exact hbi (f - h)
  have hC_bound : C * ‖f - h‖ < ε / 3 := by
    calc
      C * ‖f - h‖ ≤ (C + 1) * ‖f - h‖ := by
            exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (3 * (C + 1))) := by
            exact mul_lt_mul_of_pos_left hnorm_fh (by positivity)
      _ = ε / 3 := by
            have hne : C + 1 ≠ 0 := by positivity
            field_simp [hne]
  have hH_bound : ‖(∫ g, h g ∂haarProb SU2) - ∫ g, f g ∂haarProb SU2‖ < ε / 3 := by
    rw [norm_sub_rev]
    calc
      ‖(∫ g, f g ∂haarProb SU2) - ∫ g, h g ∂haarProb SU2‖ ≤ ‖f - h‖ := hhaar_diff
      _ < ε / (3 * (C + 1)) := hnorm_fh
      _ ≤ ε / 3 := by
            exact div_le_div_of_nonneg_left hε.le (by positivity) (by nlinarith)
  have htri : μ i f - ∫ g, f g ∂haarProb SU2 =
      (μ i f - μ i h) + (μ i h - ∫ g, h g ∂haarProb SU2) +
        ((∫ g, h g ∂haarProb SU2) - ∫ g, f g ∂haarProb SU2) := by ring
  rw [htri]
  calc
    ‖(μ i f - μ i h) + (μ i h - ∫ g, h g ∂haarProb SU2) +
        ((∫ g, h g ∂haarProb SU2) - ∫ g, f g ∂haarProb SU2)‖
        ≤ ‖(μ i f - μ i h) + (μ i h - ∫ g, h g ∂haarProb SU2)‖ +
          ‖(∫ g, h g ∂haarProb SU2) - ∫ g, f g ∂haarProb SU2‖ := norm_add_le _ _
    _ ≤ ‖μ i f - μ i h‖ + ‖μ i h - ∫ g, h g ∂haarProb SU2‖ +
          ‖(∫ g, h g ∂haarProb SU2) - ∫ g, f g ∂haarProb SU2‖ := by
          gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Real Wiener–Ikehara shift-and-subtract cancellation.** Let `w : ℕ → ℝ` be nonnegative with
Dirichlet series `W` having a simple pole of residue `κ > 0` at `s = 1` (continuous boundary
remainder `GW` on `Re s ≥ 1`). Let `c : ℕ → ℝ` be bounded (`|c n| ≤ M`) such that the weighted
Dirichlet series `L(w · c, s)` extends continuously to `Re s ≥ 1` (no pole at `s = 1`).
Then `x⁻¹ ∑_{1 ≤ n ≤ x} w n * c n → 0`, and the weighted average
`(∑_{1 ≤ n ≤ x} w n * c n) / (∑_{1 ≤ n ≤ x} w n) → 0` as `x → ∞`. -/
theorem wiener_ikehara_shift_cancel_real
    {w c : ℕ → ℝ} {W GW H : ℂ → ℂ} {κ M : ℝ}
    (hw : ∀ n, 0 ≤ w n) (hκ : 0 < κ) (hc : ∀ n, |c n| ≤ M)
    (hW : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => (w n : ℂ)) s (W s))
    (hGW : ContinuousOn GW {s : ℂ | 1 ≤ s.re})
    (hGWF : ∀ s : ℂ, 1 < s.re → GW s = W s - κ / (s - 1))
    (hHsum : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => ((w n * c n : ℝ) : ℂ)) s (H s))
    (hHcont : ContinuousOn H {s : ℂ | 1 ≤ s.re}) :
    Tendsto (fun x : ℝ => x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n * c n) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n * c n) / (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n))
      atTop (𝓝 0) := by
  have hw_lim : Tendsto (fun x : ℝ => x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n) atTop (𝓝 κ) :=
    TauCeti.LSeries.wienerIkehara_of_eventually_nonneg
      (Eventually.of_forall hw) hW hGW hGWF
  -- Shifted nonnegative sequence `a n = w n * (c n + M) ≥ 0`.
  let a : ℕ → ℝ := fun n => w n * (c n + M)
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n => by
    have h1 : -M ≤ c n := (abs_le.mp (hc n)).1
    exact mul_nonneg (hw n) (by linarith)
  have ha_sum : ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (fun n => (a n : ℂ)) s (H s + (M : ℂ) * W s) := by
    intro s hs
    have h1 := hHsum s hs
    have h2 := (hW s hs).mul_left (M : ℂ)
    refine (h1.add h2).congr_fun fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [_root_.LSeries.term_zero]
    · simp only [_root_.LSeries.term_of_ne_zero hn, a]
      push_cast
      ring
  have ha_lim : Tendsto (fun x : ℝ => x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) atTop (𝓝 (M * κ)) := by
    refine TauCeti.LSeries.wienerIkehara_of_eventually_nonneg
      (G := fun s => H s + (M : ℂ) * GW s) (Eventually.of_forall ha_nonneg)
      ha_sum (hHcont.add (continuousOn_const.mul hGW)) fun s hs => ?_
    rw [hGWF s hs]
    push_cast
    ring
  have hcancel : Tendsto (fun x : ℝ => x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n * c n) atTop (𝓝 0) := by
    have hdiff := ha_lim.sub (hw_lim.const_mul M)
    have hzero : M * κ - M * κ = 0 := sub_self _
    rw [hzero] at hdiff
    refine hdiff.congr fun x => ?_
    have hsum : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n =
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n * c n) + M * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n := by
      simp only [a, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, mul_comm (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n) M]
    rw [hsum]
    ring
  refine ⟨hcancel, ?_⟩
  have hratio : Tendsto (fun x : ℝ =>
      (x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n * c n) / (x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n))
      atTop (𝓝 (0 / κ)) := hcancel.div hw_lim hκ.ne'
  rw [zero_div] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hxne : x⁻¹ ≠ 0 := inv_ne_zero hx.ne'
  exact mul_div_mul_left _ _ hxne

/-- **One-sequence weighted Wiener–Ikehara Sato–Tate equidistribution criterion on `SU(2)`.**
Let `w : ℕ → ℝ` be nonnegative (`∀ n, 0 ≤ w n`) with Dirichlet series `W` convergent on `Re s > 1`
such that `W s - κ / (s - 1)` (`κ > 0`) agrees on `Re s > 1` with a function `GW` continuous on
`Re s ≥ 1`, and let `g : ℕ → SU2` be a sequence of `SU(2)` elements. If for every `d ≥ 1` the
weighted symmetric-power Dirichlet series `L(n ↦ w n * χ_d(g n), s)` converges on `Re s > 1` to
a function `H` continuous on `Re s ≥ 1`, then for every continuous class function `f : C(SU2, ℂ)`,
the weighted empirical averages converge to both the `SU(2)` Haar integral and the Sato–Tate Weyl
integral `(2π)⁻¹ ∫₀^π f(torusExp θ) · 4 sin²θ dθ`. -/
theorem wiener_ikehara_su2_sato_tate_equidistribution
    {w : ℕ → ℝ} {W GW : ℂ → ℂ} {κ : ℝ}
    (hw : ∀ n, 0 ≤ w n) (hκ : 0 < κ)
    (hW : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => (w n : ℂ)) s (W s))
    (hGW : ContinuousOn GW {s : ℂ | 1 ≤ s.re})
    (hGWF : ∀ s : ℂ, 1 < s.re → GW s = W s - κ / (s - 1))
    (g : ℕ → SU2)
    (hSym : ∀ d : ℕ, 1 ≤ d →
      ∃ H : ℂ → ℂ,
        (∀ s : ℂ, 1 < s.re →
          LSeriesHasSum (fun n => (w n : ℂ) * (symPower d).character (g n)) s (H s)) ∧
        ContinuousOn H {s : ℂ | 1 ≤ s.re})
    (f : C(SU2, ℂ)) (hf : ∀ u h : SU2, f (u * h * u⁻¹) = f h) :
    Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (w n : ℂ) * f (g n)) /
        ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n : ℝ) : ℂ))
      atTop (𝓝 (∫ h, f h ∂haarProb SU2)) ∧
    ∫ h, f h ∂haarProb SU2 = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..Real.pi, f (torusExp θ) * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) := by
  have hw_lim : Tendsto (fun x : ℝ => x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n) atTop (𝓝 κ) :=
    TauCeti.LSeries.wienerIkehara_of_eventually_nonneg
      (Eventually.of_forall hw) hW hGW hGWF
  have hsum_pos : ∀ᶠ x : ℝ in atTop, 0 < ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n := by
    have h1 : ∀ᶠ x : ℝ in atTop, 0 < x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n :=
      hw_lim.eventually (Ioi_mem_nhds hκ)
    filter_upwards [h1, eventually_gt_atTop (0 : ℝ)] with x hx1 hx0
    have hmul := mul_pos hx0 hx1
    rwa [mul_inv_cancel_left₀ hx0.ne'] at hmul
  -- Define the empirical average linear functionals `μ x : C(SU2, ℂ) →ₗ[ℂ] ℂ`.
  let μ : ℝ → C(SU2, ℂ) →ₗ[ℂ] ℂ := fun x =>
    { toFun := fun φ =>
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (w n : ℂ) * φ (g n)) /
          ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n : ℝ) : ℂ)
      map_add' := fun φ₁ φ₂ => by
        simp only [ContinuousMap.add_apply, mul_add, Finset.sum_add_distrib, add_div]
      map_smul' := fun a φ => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hpull : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (w n : ℂ) * (a * φ (g n)) =
            a * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (w n : ℂ) * φ (g n) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by ring
        rw [hpull, mul_div_assoc] }
  have hbound : ∀ᶠ x : ℝ in atTop, ∀ φ : C(SU2, ℂ), ‖μ x φ‖ ≤ 1 * ‖φ‖ := by
    filter_upwards [hsum_pos] with x hx φ
    simp only [μ, LinearMap.coe_mk, AddHom.coe_mk, one_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hx.le]
    rw [div_le_iff₀ hx]
    calc
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (w n : ℂ) * φ (g n)‖
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖(w n : ℂ) * φ (g n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n * ‖φ‖ := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw n)]
            exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm (g n)) (hw n)
      _ = ‖φ‖ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n := by
            rw [← Finset.sum_mul, mul_comm]
  have h0 : Tendsto (fun x : ℝ => μ x (symPowerCharacter 0)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsum_pos] with x hx
    have hne : ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hx.ne'
    simp only [μ, LinearMap.coe_mk, AddHom.coe_mk, symPowerCharacter_apply,
      character_symPower_zero, mul_one, ← Complex.ofReal_sum]
    exact (div_self hne).symm
  have hpos : ∀ d : ℕ, 1 ≤ d → Tendsto (fun x : ℝ => μ x (symPowerCharacter d)) atTop (𝓝 0) := by
    intro d hd
    obtain ⟨H, hHsum, hHcont⟩ := hSym d hd
    let c : ℕ → ℝ := fun n => ((symPower d).character (g n)).re
    have hc_eq : ∀ n, (c n : ℂ) = (symPower d).character (g n) := fun n => by
      have him := (su2_character_symPower_real_and_bounded d (g n)).1
      exact Complex.ext rfl (by simp [him])
    have hc_bound : ∀ n, |c n| ≤ (d : ℝ) + 1 := fun n => by
      have hb := (su2_character_symPower_real_and_bounded d (g n)).2
      exact (Complex.abs_re_le_norm _).trans hb
    have hHsum_real : ∀ s : ℂ, 1 < s.re →
        LSeriesHasSum (fun n => ((w n * c n : ℝ) : ℂ)) s (H s) := by
      intro s hs
      refine (hHsum s hs).congr_fun fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [_root_.LSeries.term_zero]
      · simp only [_root_.LSeries.term_of_ne_zero hn, Complex.ofReal_mul, hc_eq n]
    have hreal_lim := (wiener_ikehara_shift_cancel_real hw hκ hc_bound
      hW hGW hGWF hHsum_real hHcont).2
    have hcomplex_lim : Tendsto (fun x : ℝ =>
        (((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n * c n) / (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n) : ℝ) : ℂ))
        atTop (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal_lim)
    refine hcomplex_lim.congr fun x => ?_
    simp only [μ, LinearMap.coe_mk, AddHom.coe_mk, symPowerCharacter_apply,
      Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul]
    congr 1
    refine Finset.sum_congr rfl fun n _ => by rw [hc_eq n]
  exact su2_equidistribution_of_symPower_moments μ zero_le_one hbound h0 hpos f hf

end UniformPotentialModularityTauCeti
