# What to Read — `UniformPotentialModularity`

A quick reading map for *Uniform potential modularity of elliptic curves and all symmetric powers over fields of mixed signature* (Lean 4 `v4.35.0`, `module` mode).

## 1. Where the Unconditional Pure-Mathlib Proofs Live (`12` Core Engines)

- **`UniformPotentialModularity/Sections25/` (`6` engines covering §§2–5):**
  - `LocalParameters.lean`: odd-order involution unique fixed point (`§2.4`, Lemma 2.4 Eq. 2.4), odd-order root-exchange uniqueness, strict positive definiteness of the §2.6 tridiagonal path quadratic form (`Eq. 2.8`), integer-spacing unlinkedness under `|b|, |c| < 1/2`, and Tate shift cancellation.
  - `PhaseBound.lean`: circle phase exponential formula `Φ(exp w) = exp(2i Im w)` and `2`-Lipschitz bound (`§2.5`), interval-to-Gaussian majorization `1 ≤ e⁴ exp(-(t/T)²)` on `[T, 2T]`, and finite symmetric-kernel mass grouping.
  - `TorsionCompositum.lean`: subdirect-product commutator solvability of `G/N` (`§3.1`), minimal Frattini supplement solvability (`§3.2`), central-kernel avoidance (`§3.3`), and exact 3-term orbital reciprocal classification `(2,2,d)`, `(2,3,3)`, `(2,3,4)`, `(2,3,5)` (`Eq. 3.1`).
  - `SmallestTower.lean`: full finite Wielandt subnormal join theorem giving the unique largest subnormal subgroup `B_G(H) ⊴ H` (`§4.1`, Eq. 4.1), normality of `A ⊓ S` in `A ⊔ S` for abelian normal `A`, and vanishing of subnormal subgroups inside the point stabilizer `J` of a faithful irreducible affine step `V ⋊ J` (`Eq. 4.2`).
  - `QuarticRelation.lean`: inhomogeneous Chebyshev recurrence (`§5.2`, Eq. 5.3), exact 3-row evaluation & selected algebraic substitution vanishings of the fourth-degree relation `Q(t)` (`§5.4`, Eq. 5.4, including the `p = 3` identity row), and monic polynomial remainder reduction modulo `Q` (`§5.6`, Eq. 5.7).
  - `DyadicFibreAndA4.lean`: dyadic cyclic-inertia commutator coset identity `H' = [h₀, I]` and `h₀ H' = {a h₀ a⁻¹ | a ∈ I}` (`§5.5`, Eq. 5.5), plus the explicit `A₄ = V ⋊ H` Klein-four semidirect decomposition (`§5.1`).
- **`UniformPotentialModularity/Sections615/` (`6` engines covering §§6–15):**
  - `TowerObstruction.lean`: coprime-to-6 prime arithmetic & `φ(r) > 2` (`Eq. 1.1`), exact direct-product Fitting height `max a_i` (`§6`), direct-product subnormal functoriality, and the `C₃ × S₃` non-normality obstruction (`§8.6`, Eqs. 8.4–8.5).
  - `VarianceAndAmbiguity.lean`: Clebsch–Gordan square & variance identity `D_m²` (`§9.1`), Cauchy–Schwarz half-plane width `(1+a)/2` summability (`Eq. 9.1`), odd/prime-to-3 root-of-unity uniqueness (`§9.2`), and the `m ≥ 5` infinite-order unordered-multiset sign-flip counterexample (`§8.6`).
  - `EisensteinAndTorus.lean`: six units of `ℤ[ω]` bijecting onto `(ℤ[ω]/(3))ˣ` (`§5.3`), supersingular `y² = x³ - x` over `𝔽₁₁` (`3` roots, `11` affine points, trace `0`), and cardinality `3^n` + nontrivial order-2 inversion on `ZMod 3 × ZMod (3^(n-1))`.
  - `ElementaryLayerAction.lean`: subnormal `K ◁◁ N` (`K ⊴ H`) trivial action on lifted minimal `H`-invariant `M ≤ N` normal in `N` with `M ⊓ K = ⊥`, and prime-characteristic `(2,3)`-layer order bounds (`§13.1`).
  - `IcosahedralCentralCover.lean`: verification of all 9 numerical `A₅` and `2.A₅` squared-trace averages (`= 1`) and both squared-dimension sums (`= 60`, `Eq. 15.5`), Bézout extension `gcd(15, 20, 12) = 1`, and degree/rank arithmetic disjunction (`§15.5`).
  - `SemicircleChebyshev.lean`: exact Chebyshev semicircle orthonormality on `[-2, 2]` (`§1.3`, `§6.7`), zero mean for `m ≥ 1`, and Clebsch–Gordan product linearization.

## 2. Where the Abstract Conditional Implications & Witnesses Live (`16` Declarations)

- **`UniformPotentialModularity/Core.lean`:** Pure-Mathlib definitions and the `14` abstract assumption-packaging structures (`ThmAInput` through `ThmNInput`).
- **`UniformPotentialModularity/ConsistencyWitnesses.lean`:** Structural sample inhabitance witnesses (`nv_all_individual_inputs`, `nv_joint_all_inputs`) checking logical consistency only.
- **`UniformPotentialModularity/HeadlinesAG.lean` & `HeadlinesHN.lean`:** `14` abstract conditional-implication deductions for Theorems A–C, Corollary D, and Theorems E–N, explicitly separating cited external literature from unformalized paper-specific arithmetic-geometric and analytic steps (see `lean/CLAIM_MAP.tsv`).

## 3. Audit & Machine-Checked Verification

- `lean/CLAIM_MAP.tsv`: Exact `28`-row scope map.
- `lean/FROZEN_STATEMENTS_SHA256SUMS`: Frozen SHA-256 manifest of the `6` statement-lock files.
- `lean/PrintAxioms.lean`: `#print axioms` audit across all `28` declarations (each a subset of `[propext, Classical.choice, Quot.sound]`).
- `lean/AUDIT.md`: Full verification record and SHA-256 manifest.
- `comparator/Challenge.lean` & `comparator/comparator.json`: Sandboxed Lake Comparator targets.
