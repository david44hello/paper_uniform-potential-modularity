# UniformPotentialModularity (Lean 4)

Lean `v4.35.0` (`module` mode) formalization of the unconditional algebraic, group-theoretic, representation-theoretic, and analytic engines and multi-step conditional headline deductions for *Uniform potential modularity of elliptic curves and all symmetric powers over fields of mixed signature*.

## Quick Reproduction

```sh
lake build UniformPotentialModularity
lake env lean PrintAxioms.lean
```

All 28 declarations in `CLAIM_MAP.tsv` build with zero errors, zero warnings, zero `sorry`, and axiom lists that are subsets of Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

See `WHAT_TO_READ.md` for a guided tour, `CLAIM_MAP.tsv` for exact declaration-to-paper mapping, and `AUDIT.md` for the verification record and SHA-256 manifest.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see `LICENSE`.
