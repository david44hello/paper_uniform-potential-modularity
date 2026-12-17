# One Number Field Makes Every Elliptic Curve and All Symmetric Powers Automorphic

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v201` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25318027](https://doi.org/10.5281/zenodo.25318027)

This repository contains the frozen manuscript (`v201`), public LaTeX source, pure-Mathlib Lean 4 formalization companion (`lean/` and `comparator/`), and `TauCeti` deepening companion (`lean_tauceti/`) for *One Number Field Makes Every Elliptic Curve and All Symmetric Powers Automorphic*.

*(Note: `lean/CLAIM_MAP.tsv` preserves its frozen statement-lock line anchors from the pre-typesetting manuscript draft while all theorem letters, section numbers, and statements match `v201` identically.)*

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/uniform_potential_modularity_v201.pdf` | Frozen `v201` manuscript PDF (138 pages) |
| `paper/uniform_potential_modularity.tex` | Public LaTeX source for `v201` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`UniformPotentialModularity`, `28` compared declarations: `12` unconditional core engines + `2` consistency witnesses + `14` conditional deductions for Theorems A–N, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `lean_tauceti/` | `TauCeti` (`rev 040e460d`) deepening companion (`UniformPotentialModularityTauCeti`, `20` unconditional declarations covering `SU(2)` symmetric-power Sato–Tate, Chebotarev splitting, projective central covers, and Brauer induction, `0` custom axioms) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

| Companion / Category | Declarations | Status |
| --- | ---: | --- |
| `lean/` — Unconditional Pure-Mathlib Core Engines | 12 | `UNCONDITIONAL-CORE` (`PROVED`, Lean's three standard axioms) |
| `lean/` — Constructive Consistency Witnesses | 2 | `CONSISTENCY-WITNESS` (`PROVED`, interface satisfiability) |
| `lean/` — Conditional Main-Theorem Deductions (Theorems A–N) | 14 | `CONDITIONAL-DEDUCTION` (`PROVED GIVEN` explicit typed interfaces) |
| `lean_tauceti/` — `TauCeti` Deepening Companion | 20 | `PROVED` (Lean's three standard axioms, over `TauCeti` rev `040e460d`) |

Selected algebraic, representation-theoretic, and deductive steps of the proofs are verified in Lean 4 and checked with `lake comparator` using `nanoda 0.4.32`. The fourteen conditional deductions of Theorems A–N use explicit satisfiable interfaces separating cited literature from unformalized automorphic, analytic, and arithmetic-geometric steps. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), [`comparator/README.md`](comparator/README.md), and [`lean_tauceti/README.md`](lean_tauceti/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && lake build UniformPotentialModularity && lake env lean PrintAxioms.lean)
(cd lean_tauceti && lake build UniformPotentialModularityTauCeti && lake env lean PrintAxioms.lean)
```

For the sandboxed comparator check (`nanoda 0.4.32`), see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, `TauCeti` deepening companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, `lean_tauceti/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
