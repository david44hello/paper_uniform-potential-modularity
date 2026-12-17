# Verification Audit — UniformPotentialModularityTauCeti (`lean_tauceti/`)

## Pinned Dependencies & Toolchain

- **Lean Toolchain:** `leanprover/lean4:v4.35.0` (`module` mode across all `.lean` files, Apache-2.0 header line 1 + `module` line 2).
- **`TauCeti` Dependency:** `https://github.com/TauCetiProject/TauCeti.git`, pinned commit `040e460d13a512f97280ca701265d75f71114490`.
- **Package Configuration & Claim Map SHA-256:**
- `lean_tauceti/lakefile.toml`: `1b318ab22d22d218f82a5c33544f29175f83271eff5e31c17c3cf3a54683dfaa`
- `lean_tauceti/lake-manifest.json`: `fd8c8911b2f275099572385882f64993b07c6420faa407601e1caaff2c016eb7`
- `lean_tauceti/lean-toolchain`: `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c`
- `lean_tauceti/CLAIM_MAP.tsv`: `3456f107c6ce49979e1dc5fd98ec61c51598490f8c228ec450577f7acabeb5ca`

## Build, Axiom, and Kernel Replay Receipts

- **Full Library Build (`lake build UniformPotentialModularityTauCeti`):** `PASS` (`5133` jobs, `0` errors, `0` warnings, `0` placeholders, `0` forbidden constructs; `1200` total lines across `lean_tauceti/` `.lean` files).
- **Axiom Audit (`lake env lean PrintAxioms.lean`):** All `20/20` mapped theorems have axiom lists that are subsets of `[propext, Classical.choice, Quot.sound]` (`0` custom axioms, `0` `sorryAx`, `0` `Lean.ofReduceBool`).
- **Kernel Replay (`lake env leanchecker --verbose`):** `PASS` across all `5` modules (`UniformPotentialModularityTauCeti`, `SU2SatoTateWienerIkehara`, `ChebotarevSplitting`, `ProjectiveCentralCover`, `BrauerFrattiniInduction`).

## Source File SHA-256 Manifest

- `lean_tauceti/PrintAxioms.lean` (`32` lines): `710138f2d8a46407e5135d22262dcaa73720a3b8bc96e4c5063d8520e912755b`
- `lean_tauceti/UniformPotentialModularityTauCeti/BrauerFrattiniInduction.lean` (`283` lines): `e2c5521fd6bcd9ec07b42db99d8d826a801f93221e47fcbf00e3caba1bd523cd`
- `lean_tauceti/UniformPotentialModularityTauCeti/ChebotarevSplitting.lean` (`138` lines): `9fb3b4b1853fd4df2d502112e9154f60378bb08495bbbfba4cf1912c0ee48268`
- `lean_tauceti/UniformPotentialModularityTauCeti/ProjectiveCentralCover.lean` (`342` lines): `fca44254893ceaa47ed40c2d434bfbbc07266457d72b13bafa0a8e209768facf`
- `lean_tauceti/UniformPotentialModularityTauCeti/SU2SatoTateWienerIkehara.lean` (`398` lines): `369cf0c9b9e99d69a7818da14e01fe07d76165c3fe3a308aec123ce336091b8a`
- `lean_tauceti/UniformPotentialModularityTauCeti.lean` (`7` lines): `958f7677d973aa452985040911961e36ee7199f5a9a5a2c6031761e9e3c297c7`

## Scope Summary

- **`20` mapped `UNCONDITIONAL-CORE` theorems** (plus `2` exposed helper definitions `regChar`, `trivMinusRegChar`) across `4` modules (`SU2SatoTateWienerIkehara.lean` [`5`], `ChebotarevSplitting.lean` [`3`], `ProjectiveCentralCover.lean` [`6`], `BrauerFrattiniInduction.lean` [`6`]): proved directly on top of `TauCeti` (`040e460d`) and Mathlib (`v4.35.0`) with zero `sorry` and zero custom axioms.
- Standalone one-sequence weighted `SU(2)` class-function equidistribution, number-field Chebotarev, projective-linearization, Brauer-induction, and Frattini engines; no full baseline interface input is removed end-to-end by this companion alone (joint relative-class natural-cutoff prime laws, the analytic inputs, global automorphic potential-modularity lifting, base change, analytic transfer, and arithmetic-geometric realizations remain outside scope).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see `LICENSE`.
