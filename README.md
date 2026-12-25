# Mirror-Symmetric Red–Blue Colorings First Force Three Equally Spaced Reds or 29 Equally Spaced Blues at Length 811

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/ZSHRH.NTVLK  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25638819  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25605647

## Abstract

A palindromic red-blue coloring of {1,...,n} is admissible for (3, 29) if it reads identically from both ends and contains neither a monochromatic red 3-term arithmetic progression nor a monochromatic blue 29-term arithmetic progression. Following Ahmed, Kullmann, and Snevily (2014), the first palindromic van der Waerden threshold p is the largest integer such that every positive length up to p admits an admissible coloring; they conjectured the threshold pair (810, 821). Using parity-preserving end deletion together with two published admissible witnesses of lengths 809 and 820 (trimming five positions from each end of the length-820 word yields an admissible word of length 810), we confirm that every length through 810 is admissible and reduce both the first threshold p = 810 and the largest admissible odd length 809 to the single exclusion of length 811. We specify the canonical 811-variable, 176,175-clause DIMACS CNF formula encoding admissible length-811 colorings directly from the mathematical definition, and report complete LRAT verification of its unsatisfiability over an exhaustive binary decision partition into 940,573 pairwise disjoint terminal leaves beneath 1,024 depth-10 cubes (62,641 multi-step March refinement events expanding to 939,549 elementary binary branch decisions beneath the roots, exact rational cover measure 1, every leaf refuted in binary LRAT format using unmodified CaDiCaL 2.1.3 and checked twice with two separately compiled binaries of LRAT-Trim). This confirms the first number of the pair (810, 821) that Ahmed, Kullmann, and Snevily conjectured in 2014, proving that the largest admissible odd length is 809 and p = 810. Because the full stream of binary LRAT certificates totals 11.33 TiB (11,603.28 GiB), the complete leaf proofs were verified in flight and not retained on disk; cryptographic digests for all 940,573 leaves and 2,736 compressed proof samples (34.06 GiB uncompressed, all re-verified on disk with both LRAT-Trim binaries) are preserved. The second palindromic threshold (conjectured to be 821, corresponding to even lengths n >= 822) remains open.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32). Of the 12 compared statements, 10 — Lemma 2.1, Proposition 2.2 (with Table 1), Theorem 1.2, Proposition 3.1 (with Table 2), Proposition 3.2, and the Section 4.1 Cube-and-Conquer, pure-RUP soundness, leaf-count, and non-vacuity statements — are proved unconditionally using only Lean's three standard axioms, and the 2 forms of Corollary 4.1 deduce that length 811 fails, the largest admissible odd length is 809, and the first palindromic van der Waerden threshold for (3, 29) is p = 810 given one external computer-checked unsatisfiability input (the `LRAT-Trim` refutation of `mirror-811.cnf`, passed as a theorem input rather than an axiom). The external SAT/LRAT refutation run (Section 4) and the canonical ASCII DIMACS file SHA-256 digest and byte length (Section 3) are not formalized in Lean.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_palindromic-van-der-waerden-3-29-threshold/

## Contents

- `paper/palindromic_vdw_3_29_threshold_v2.pdf`: the paper (v2, 8 pages).
- `paper/palindromic_vdw_3_29_threshold_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 15:40:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981456** (`2026-12-24 17:52:55 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 19:30:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981593** (`2026-12-25 19:50:20 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
