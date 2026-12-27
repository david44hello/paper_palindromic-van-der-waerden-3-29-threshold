# The Palindromic van der Waerden Thresholds for (3, 29) Are (810, 821)

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/ZSHRH.NTVLK  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25678734  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25605647  
**Hexagon Math:** https://hexagonmath.org/2612.07922

## Abstract

We confirm the pair (810, 821) conjectured by Ahmed, Kullmann, and Snevily for palindromic red–blue colorings avoiding three equally spaced red positions and 29 equally spaced blue positions. Such a coloring exists exactly at the positive odd lengths through 809 and the positive even lengths through 820. The earlier version established the odd cutoff. Here we complete the even case by excluding length 822. We give the two published lower witnesses and specify Boolean formulas for lengths 811 and 822. For each formula we report a partition of the assignment space and checks of every terminal refutation by two builds of the same proof checker. The reduction takes the two computational exclusions as external premises. This paper gives the inputs for independent recomputation. The partitions, verification records and proof streams are not distributed.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold/tree/main/lean (checked with `lake comparator` and nanoda 0.4.32).

**The Lean proof covers version 2 only.** It establishes the first threshold `p = 810` given the external computer check at length `811`. The new exclusion at length `822`, the second threshold `q = 821` and the span `11` are not formalized in Lean.

Theorem numbers as in version 3 of the paper. The Lean files retain the earlier statements of Theorem 1.2 and Corollary 4.1.

Of the 12 compared statements, 10 are proved unconditionally using only Lean’s three standard axioms. These cover end deletion (Lemma 2.1), the witnesses and lower bounds (Proposition 2.2 and Table 1), the reduction to excluding length `811` (Theorem 1.2), the general encoding and the clause counts for `811` (Proposition 3.1), and the forced blue center at length `811` (Proposition 3.2). They also cover the soundness of binary partitions and reverse unit propagation (RUP), arithmetic checks on the length-`811` totals, and an explicit RUP refutation with the center fixed red.

The two forms of Corollary 4.1 take the external computer check of `mirror-811.cnf` as a theorem input, either as unsatisfiability of the formula or as a complete binary partition with valid RUP refutations at every leaf. Both deduce that length `811` fails, the largest admissible odd length is `809`, and `p = 810`. No custom axioms are added.

The encoding bijection and clause widths hold in Lean for every length, including `822`. The numerical clause counts are proved only for `811` (Table 2 in version 2, the unnumbered table in Proposition 3.1 in version 3). Lean does not verify the length-`822` partition or its totals in Table 2 of version 3. The SAT runs and LRAT-Trim checks for both lengths in Section 4, and the DIMACS file byte lengths and SHA-256 digests in Section 3, are not formalized in Lean.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_palindromic-van-der-waerden-3-29-threshold/

## Contents

- `paper/palindromic_vdw_3_29_threshold_v3.pdf`: the paper (v3, 5 pages).
- `paper/palindromic_vdw_3_29_threshold_v3.tex`: its LaTeX source.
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
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 07:30:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981809** (`2026-12-27 07:42:47 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
