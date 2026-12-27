<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Covers version 2 only** (`p = 810`, proved using a named external computer check for Corollary 4.1; zero custom Lean axioms). The version 3 exclusion at length `822`, the second threshold `q = 821`, and the span `11` are not formalized in Lean.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_palindromic-van-der-waerden-3-29-threshold/
<!-- LIVE-LINKS-END -->

# Mirror-Symmetric Red–Blue Colorings First Force Three Equally Spaced Reds or 29 Equally Spaced Blues at Length 811: Lean 4 proofs

Theorem numbers as in version 1 of the paper.

In Lean 4 (`v4.35.0`), 10 of the 12 compared theorems — Lemma 2.1, Proposition 2.2 (with Table 1), Theorem 1.2, Proposition 3.1 (with Table 2), Proposition 3.2, and the Section 4.1 Cube-and-Conquer, RUP soundness, leaf-count, and non-vacuity statements — are proved unconditionally with no external hypotheses and no axiom added. The two forms of Corollary 4.1 deduce that length `811` fails, the largest admissible odd length is `809`, and the first palindromic van der Waerden threshold for `(3, 29)` is `p = 810` given one external computer-checked unsatisfiability input (the `LRAT-Trim` refutation of `mirror-811.cnf`, which is not formalized in Lean and is passed as a theorem input rather than an axiom). The second palindromic threshold (`q = 821`, corresponding to even lengths `n ≥ 822`, established in version 3 of the paper) is not formalized in Lean; this Lean companion covers version 2 (`p = 810`) only.

**Proved unconditionally (10 compared theorems, no external hypotheses):**

- **Lemma 2.1** (`PalindromicVDW.Paper.lemma_2_1`): parity-preserving end deletion for every length `n ≥ 3`, parity descent to all positive `m ≤ n` with `m ≡ n (mod 2)`, and its contrapositive.
- **Proposition 2.2 and Table 1** (`PalindromicVDW.Paper.proposition_2_2`): kernel-checked admissibility of the published length-809 (`35` left-half / `70` total red positions, blue center `405`) and length-820 (`38` left-half / `76` total red positions) colorings (Ahmed, Kullmann, and Snevily, 2014, Table A.15), the derived length-810 coloring (fivefold end deletion of the length-820 witness), and existence of admissible colorings for all odd `1 ≤ n ≤ 809`, all even `2 ≤ n ≤ 820`, and all `1 ≤ n ≤ 810`.
- **Theorem 1.2** (`PalindromicVDW.Paper.theorem_1_2`): unconditional admissibility for every `1 ≤ n ≤ 810` and complete reduction of largest admissible odd length `809` and first threshold `p = 810` to the single finite exclusion at length `811`.
- **Proposition 3.1 and Table 2** (`PalindromicVDW.Paper.proposition_3_1_bijection`, `PalindromicVDW.Paper.proposition_3_1_counts`): exact bijection between satisfying truth assignments of `phiCNF n` and admissible palindromic `(3, 29)` colorings for every `n : ℕ` (in particular `n = 811`), exact clause widths (`2`, `3`, `29`), and exact clause counts for `phiCNF 811` (`810 + 164,025 + 11,340 = 176,175`).
- **Proposition 3.2** (`PalindromicVDW.Paper.proposition_3_2`): unsatisfiability of `Φ_{811} ∧ X_{406}` and forced blue center position `406` in every admissible length-811 coloring.
- **Section 4.1 Cube-and-Conquer and RUP soundness** (`PalindromicVDW.Paper.cube_tree_partition_sound`, `PalindromicVDW.Paper.rup_refutation_sound`, `PalindromicVDW.Paper.refinement_counts_811`, `PalindromicVDW.Paper.nonvacuity_center_rup`): exact rational path-length weight sum `∑ 2^{-|L|} = 1`, unique terminal leaf satisfaction, Cube-and-Conquer UNSAT transfer, abstract pure-RUP refutation soundness, arithmetic consistency identities for the printed Section 4.1(a) and Table 3 totals (`940,573` leaves, `62,641` refinements, `1,002,190` child cubes, `1,003,214` ledger records, `10 + 11 * 4 = 54` for the reported upper bound on assumed literals), and a valid RUP refutation witness for `Φ_{811} ∧ X_{406}` showing non-vacuity.

**Proved given external computer checks (2 compared theorems, no axiom added):**

- **Corollary 4.1** (`PalindromicVDW.Paper.corollary_4_1`, `PalindromicVDW.Paper.corollary_4_1_of_cube_rup`): deduces all conclusions of Corollary 4.1 (length `811` fails, all `1 ≤ n ≤ 810` are admissible, all odd `n ≥ 811` fail, largest admissible odd length `809`, and first threshold `p = 810`) from the external SAT/LRAT computer-checked unsatisfiability result for `mirror-811.cnf` (`phiCNF 811`), passed as a theorem input (either directly as an unsatisfiability hypothesis or as a complete binary decision tree partition whose terminal leaf formulas each have a valid RUP refutation). This external computer check is not formalized in Lean.

**External inputs and items not formalized in Lean:**

- **External SAT/LRAT refutation run (`mirror-811.cnf`, Section 4):** assumed as an explicit hypothesis in Corollary 4.1 and not formalized in Lean. It was verified outside Lean using `March`, `CaDiCaL 2.1.3`, and `LRAT-Trim --forward --rup` (`1,024` depth-10 root cubes, `62,641` multi-step refinements, `940,573` terminal leaves, `11.331 TiB` of binary LRAT certificates checked twice in flight, with `2,736` compressed samples retained and re-verified). Replaying `11.331 TiB` of binary LRAT proofs in Lean's kernel is impractical.
- **Canonical ASCII DIMACS file SHA-256 digest and byte length (Section 3):** not formalized in Lean; the ordered mathematical CNF formula, widths, counts, and bijection are proved in Lean.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements, definitions, and external check. The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-29-threshold).

`RegistryChallenge.lean` is the one file with open proofs. It states all 12 compared theorems with all definitions for an independent check with `lake comparator`.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 12 distinct declarations across 12 mapped rows (2 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

The library has 10 Lean files with about 2,340 lines. The first build takes under a minute after Mathlib cache download. To print the kernel axiom dependencies of all 12 compared theorems directly, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
