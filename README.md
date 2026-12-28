# Below Critical Mass, the 3D Quartic Quantum Field Allows Only Two Locally Normal Pure Phases

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/RNPXB.CGVZW  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25677890  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25677889

## Abstract

We study the locally normal Gibbs states of the three-dimensional continuum quartic field (φ⁴₃) at zero external field. These are the laws on all of space that satisfy the conditional equations of the model and are absolutely continuous, in every bounded region, with respect to the law on a large torus. For every positive coupling and every renormalized mass below the critical mass, we prove that each such state is a unique mixture of the two known ordered phases. Hence there are no other pure phases in this class, and no state in it breaks translation symmetry, for example by an interface that stays at a fixed place. At every real mass we also give a quantitative bound in finite volume. Take a locally normal law on a ball of radius H that satisfies the conditional equations on every strictly interior ball. A fixed translation then changes its restriction to a fixed concentric ball, in total variation, by at most a constant times 1/√(log H) for all large H. The proof compares a reverse martingale on spheres with the decay of angular modes. A pressure comparison on two flat charts bounds the normalization cost by a constant times the surface area, and a two-copy moment estimate identifies the translation invariant states.

## Lean 4 Verification (Partial Formalization)

Lean 4 source: https://github.com/david44hello/paper_ordered_phases_quartic_field/tree/main/lean

**Partial formalization:** Lean 4 (`v4.37.1`) checked three conditional compared statements for version 1—Theorems 1.1, 3.1, and 25.1 (3 compared statements: 0 unconditional, 3 conditional)—verified against their stated declarations with `lake comparator` and independently checked with `nanoda 0.4.32`. Theorem 3.1 is proved from named outside inputs alone (results of Goel and Zhao, passed as theorem hypotheses and assumed rather than proved in this package). Theorems 1.1 and 25.1 additionally assume named outside inputs (results of Goel, Zhao, Peroni and Weber, Ding–Song–Sun, and Gaussian hypercontractivity through degree four, passed as theorem hypotheses) **and** unproved steps of this paper's own proof—specifically the five open construction groups in `Ordered.CylinderData.Built` (the cylinder construction in Sections 10–23 and its path representation used in Section 24). There are no custom Lean axioms (only Lean's standard axioms) and no external computations. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact scope, missing arguments, outside inputs, and verification instructions.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_ordered_phases_quartic_field/

## Contents

- `paper/ordered_phases_quartic_field_v1.pdf`: the paper (v1, 57 pages).
- `paper/ordered_phases_quartic_field_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 partial formalization (see [`lean/README.md`](lean/README.md)).
- `LICENSE`, `NOTICE`, `third_party/Apache-2.0.txt`: repository license and notices for adapted earlier Apache-2.0 material.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- New Lean 4 proofs and repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. Earlier material incorporated under the Apache License 2.0 (in `lean/QuarticField/` and eight adapted files under `lean/Ordered/Proofs/`) retains those terms; see [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), and [`third_party/Apache-2.0.txt`](third_party/Apache-2.0.txt).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ordered_phases_quartic_field/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_ordered_phases_quartic_field/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (623 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 00:32:21 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-28 00:32 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_ordered_phases_quartic_field/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_ordered_phases_quartic_field/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 07:00:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981805** (`2026-12-27 07:16:18 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
