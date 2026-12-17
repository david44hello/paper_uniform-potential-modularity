# Verification Audit — UniformPotentialModularity

## Frozen Statement Lock Manifest (`FROZEN_STATEMENTS_SHA256SUMS`)

- Manifest SHA-256: `d7cbc175cf999e8e09ff88a498acf48595746d3990754031a30421ada40855ce` (`6/6 OK`)
- `lean/UniformPotentialModularity/Core.lean`: `9c78402963fb650709451956d0f472b89df6516c43c1cc869fe7e4cccbf1625e`
- `comparator/Challenge.lean`: `97e98f988ef55cd04d87e296e83b4f70a46e76d20aa253f9c961f6cc0837a5c3`
- `comparator/comparator.json`: `ff394c5fe83c728fee6c0dfc87c56c8b767cc791f81cbdf0aa57e5deb8f3d1b9`
- `lean/CLAIM_MAP.tsv`: `8d26ef68f791e41901bfffec95ed47c8b93badeccb704783a2b020448e7e33d6`
- `lean/lakefile.toml`: `126a84d3d33f4851aa5a9ae7d940110786e75e95d1b295d1ff4cec38a67cbd52`
- `comparator/lakefile.toml`: `74d20b7c1a164680f642d89995c605273aa2c208afe609005fec821ff4b9c690`

## Build, Axiom, and Kernel Verification Receipts

- **Toolchain:** `leanprover/lean4:v4.35.0` (`module` mode across all `.lean` files, Apache-2.0 header line 1 + `module` line 2).
- **Full Library Build (`lake build UniformPotentialModularity`):** `PASS` (`3535` jobs, `0` errors, `0` warnings, `0` placeholders, `0` forbidden constructs; `4454` total lines across `lean/` `.lean` files).
- **Axiom Audit (`lake env lean PrintAxioms.lean`):** All `28/28` mapped declarations have axiom lists that are subsets of `[propext, Classical.choice, Quot.sound]` (`0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`); `#check @` displays exact input and output types for all `14` conditional headline declarations (`thm_A` through `thm_N`).
- **Sandboxed Lake Comparator (`3/3 PASS`):**
  1. `lake --no-cache comparator --config=comparator.json` (standard, bundled `nanoda` + Lean default kernel): **PASS (`Your solution is okay!`)** — definitional declaration-type equality verified across all `28/28` theorems.
  2. `lake --no-cache comparator --config=comparator.json --paranoid` (bundled `nanoda`, Lean paranoid kernel, `lean4lean` [`45,126` decls], `con-leche --verified` [`45,129` decls], `con-ron --verified` [`45,129` decls], Lean default kernel): **PASS (`Your solution is okay!`)**.
  3. `lake --no-cache comparator --config=comparator_ext.json` (standalone external `nanoda 0.4.32` + Lean default kernel): **PASS (`Your solution is okay!`)**.

## Source File SHA-256 Manifest

- `comparator/Challenge.lean` (`513` lines): `97e98f988ef55cd04d87e296e83b4f70a46e76d20aa253f9c961f6cc0837a5c3`
- `lean/PrintAxioms.lean` (`52` lines): `09e8b3ab19121c66c9b165a9178bdc3bc5a61f4eba7abecb06a3b6744d94b08f`
- `lean/UniformPotentialModularity/ConsistencyWitnesses.lean` (`344` lines): `e4235df8a6abd20bf2723f339d13bbe7de10e3d37b4edd911c236fb55faaa086`
- `lean/UniformPotentialModularity/Core.lean` (`638` lines): `9c78402963fb650709451956d0f472b89df6516c43c1cc869fe7e4cccbf1625e`
- `lean/UniformPotentialModularity/HeadlinesAG.lean` (`201` lines): `d84b755877c612314127fd8d37b0a17f45c88f364560742ae0453e8d5a3718a8`
- `lean/UniformPotentialModularity/HeadlinesHN.lean` (`127` lines): `67a363e13e08b0320a86b4d9d62e0b89c09de96a4156fdb684931a45f5ad79d8`
- `lean/UniformPotentialModularity/Sections25/DyadicFibreAndA4.lean` (`329` lines): `0c69015832ebf8b24f4a1f79bf26c554fcdd6c4c78781eb7436fd3ca7078ba4d`
- `lean/UniformPotentialModularity/Sections25/LocalParameters.lean` (`124` lines): `a2711f8f4f79df16decec2eea5d6d9e4936c96414bfa53ff788f499cda9492ef`
- `lean/UniformPotentialModularity/Sections25/PhaseBound.lean` (`159` lines): `c0cb9a2183c89edafe8fe62b40cba8a859a9e9b974f777661649774e4cf6faf8`
- `lean/UniformPotentialModularity/Sections25/QuarticRelation.lean` (`214` lines): `8bb92c21a3c4538b26585d1a551ae37dca489fc22208ebbd49ca6f64002ebe13`
- `lean/UniformPotentialModularity/Sections25/SmallestTower.lean` (`555` lines): `5fe7b21c89086c2c490e53de8d52e0961b247eacc5bd4c420a18842bfdbfd5ac`
- `lean/UniformPotentialModularity/Sections25/TorsionCompositum.lean` (`397` lines): `b232051f45de3cb71abb53b3b48e2d4aa96822a671b36d3b7d0d0f83d380b159`
- `lean/UniformPotentialModularity/Sections25.lean` (`9` lines): `05bd8fb0d47dca4ee134887bdf6c6718a4566178d63a6b19fc609b467d455a25`
- `lean/UniformPotentialModularity/Sections615/EisensteinAndTorus.lean` (`92` lines): `3a189095a9d19e13b91176552ec5d14e42be04f5e2eae5b4c1b4dee8cf4e8a04`
- `lean/UniformPotentialModularity/Sections615/ElementaryLayerAction.lean` (`200` lines): `b56f3334d414098e20ec56772905742a68a764ce19db53c7c12c73fe6f3e300e`
- `lean/UniformPotentialModularity/Sections615/IcosahedralCentralCover.lean` (`84` lines): `621d453a7c63882e1ae88a1815035586a960f7a5d87cc62000325684ce0c120d`
- `lean/UniformPotentialModularity/Sections615/SemicircleChebyshev.lean` (`266` lines): `0c56dc63cd40a8e53a836299c82dedf28cf72055a4a8496d3af247af77e98030`
- `lean/UniformPotentialModularity/Sections615/TowerObstruction.lean` (`415` lines): `88e2f20aac12c8321f57ec517e8fbeb1336ce40e579fbec7baa7ecb43ee09113`
- `lean/UniformPotentialModularity/Sections615/VarianceAndAmbiguity.lean` (`230` lines): `d0d5ea788a09ce6921a6a93c6fee048b0d00a2791ed5e305bf25626bd1a9befa`
- `lean/UniformPotentialModularity/Sections615.lean` (`9` lines): `535b3290c182528be08b1bca8b02146e73833b590a4ef4f621f3773bd8734fd1`
- `lean/UniformPotentialModularity.lean` (`9` lines): `cbcb31b7dd3da5a8ee23c988a15cc3b402c75c2071cefdf0a04183fe3cf136a6`

## Scope Summary

- **`12` `UNCONDITIONAL-CORE` declarations:** Proved directly in pure Mathlib with zero custom axioms across `Sections25/` (`6` engines covering §§2–5) and `Sections615/` (`6` engines covering §§6–15).
- **`2` `CONSISTENCY-WITNESS` declarations (`nv_all_individual_inputs`, `nv_joint_all_inputs`):** Concrete sample inhabitance proofs for `ThmAInput` through `ThmNInput` individually and jointly (structural consistency checks only; global arithmetic and analytic realizations remain external).
- **`14` `CONDITIONAL-DEDUCTION` declarations (`thm_A` through `thm_N`):** Abstract conditional-implication and assumption-packaging deductions over typed interfaces combining cited external literature results with unformalized paper-specific arithmetic-geometric and analytic steps (explicitly documented per declaration in `CLAIM_MAP.tsv` and `WHAT_TO_READ.md`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see `LICENSE`.
