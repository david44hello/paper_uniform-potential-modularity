# One Extension Is All You Need for Non-CM Elliptic Curves over a Fixed Totally Real Field

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v2
**Permanent record:** https://mathpreprints.org/CPNAK.JQITS
**Zenodo DOI (v2):** https://doi.org/10.5281/zenodo.25566999
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25318027
**Hexagon preprint:** https://hexagonmath.org/2612.03307
**Timestamp proofs:** https://github.com/david44hello/paper_uniform-potential-modularity/tree/main/timestamps

[Read the v2 paper](paper/uniform_potential_modularity_v2.pdf) · [v2 LaTeX source](paper/uniform_potential_modularity_v2.tex)

## Abstract

For every totally real number field F we construct a single finite totally real extension B/F over which every non-CM elliptic curve defined over F is modular. We can choose B linearly disjoint from the compositum of all solvable extensions of F and all torsion fields of all elliptic curves over F. We construct infinitely many nonnormal extensions E of mixed signature containing B on which every positive symmetric power of every such curve is cuspidal automorphic, with its prescribed parameters at every place. These fields can be chosen simultaneously. Even their infinite compositum preserves the entire joint adelic Galois image of the original curves. In particular no curve acquires a new prime-degree isogeny. For the automorphy theorem alone one can start directly over the rationals for all non-CM elliptic curves over the rationals. Write M for the smallest field containing E obtainable from B by successive cyclic extensions. We prescribe Gal(M/E) as any nontrivial finite solvable group and the restriction map obtained on replacing B by the maximal totally real subfield of E as any quotient of order coprime to six. The normal closures have unbounded Fitting height above their maximal totally real subfields. The permutation character lies outside the complex span of line inductions along cyclic towers. Automorphy persists on every intermediate field between E and M and on further cyclic towers. This gives completed Rankin-Selberg products against cusps of arbitrary rank and joint Sato-Tate for independent pairs in every relative conjugacy class. For all non-CM regular algebraic Hilbert cusp forms simultaneously we obtain the automorphy theorem directly over F with the second quotient trivial.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_uniform-potential-modularity/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 14 of 28 checked statements are proved unconditionally (12 algebraic and representation-theoretic core engines across Sections 1–15 and 2 interface-consistency witnesses), and 14 (conditional deductions of Theorems A–C, Corollary D, and Theorems E–N) are proved conditionally from explicit interfaces separating external literature and unformalized automorphic, analytic, and arithmetic-geometric steps passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems A–N and Corollary D themselves are not formalized in Lean as stated.

## License

- **Manuscript and LaTeX source (`paper/`):** All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0 (see `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 13:21:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
