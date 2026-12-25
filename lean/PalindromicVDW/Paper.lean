-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import PalindromicVDW.Defs
import PalindromicVDW.Parity
import PalindromicVDW.Witnesses
import PalindromicVDW.CNF
import PalindromicVDW.CubeAndConquer

/-!
# Compared Theorems for Paper Version 1

Proves every numbered result of *Mirror-Symmetric Red–Blue Colorings First Force Three Equally
Spaced Reds or 29 Equally Spaced Blues at Length 811* (version 1) under the exact names and
signatures matched by `RegistryChallenge.lean`.
-/

@[expose] public section

namespace PalindromicVDW.Paper

open PalindromicVDW

/-- **Lemma 2.1** (Parity-preserving end deletion): for every `n ≥ 3` and every admissible
    palindromic `(3, 29)` coloring `w` of length `n`, the trimmed coloring `trimColoring w` of
    length `n - 2` is admissible. Consequently:
    (i) an admissible coloring of length `n` yields an admissible coloring of every positive
    length `1 ≤ m ≤ n` with `m % 2 = n % 2`; and
    (ii) if positive length `n₀` admits no admissible coloring, then no length `n ≥ n₀` with
    `n % 2 = n₀ % 2` admits an admissible coloring. -/
theorem lemma_2_1 :
    (∀ (n : ℕ), 3 ≤ n → ∀ (w : Coloring n), IsAdmissible n w →
      1 ≤ n - 2 ∧ IsAdmissible (n - 2) (trimColoring w)) ∧
    (∀ (m n : ℕ), 1 ≤ m → m ≤ n → m % 2 = n % 2 → HasAdmissible n → HasAdmissible m) ∧
    (∀ (n₀ n : ℕ), 1 ≤ n₀ → n₀ ≤ n → n % 2 = n₀ % 2 → ¬ HasAdmissible n₀ → ¬ HasAdmissible n) := by
  exact ⟨fun _ hn _ hw => ⟨by omega, isAdmissible_trimColoring hn hw⟩,
         fun _ _ hm hmn hpar hn => hasAdmissible_of_le_of_parity hm hmn hpar hn,
         fun _ _ hn₀ hle hpar hfail => not_hasAdmissible_of_ge_of_parity hn₀ hle hpar hfail⟩

/-- **Proposition 2.2** and **Table 1** (Admissible colorings for all `n ≤ 810`):
    the published Table 1 colorings `witness809` (35 left-half red positions, 70 red total, blue
    center position 405) and `witness820` (38 left-half red positions, 76 red total) are admissible,
    the Table 1 coloring `witness810` (38 left-half red positions, 76 red total) equals
    `witness820` trimmed by 5 positions from each end and is admissible, and hence every odd length
    `1 ≤ n ≤ 809`, every even length `2 ≤ n ≤ 820`, and every positive length `1 ≤ n ≤ 810` admits
    an admissible palindromic `(3, 29)` coloring. -/
theorem proposition_2_2 :
    IsAdmissible 809 witness809 ∧
    IsAdmissible 820 witness820 ∧
    IsAdmissible 810 witness810 ∧
    (∀ (i : Fin 810) (h : i.val + 5 < 820), witness810 i = witness820 ⟨i.val + 5, h⟩) ∧
    leftReds809.length = 35 ∧ redCount witness809 = 70 ∧
    witness809 (404 : Fin 809) = Color.blue ∧
    leftReds820.length = 38 ∧ redCount witness820 = 76 ∧
    leftReds810.length = 38 ∧ redCount witness810 = 76 ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 809 → Odd n → HasAdmissible n) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ 820 → Even n → HasAdmissible n) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 810 → HasAdmissible n) := by
  rcases witness809_meta with ⟨h809l, h809r, h809c⟩
  rcases witness820_meta with ⟨h820l, h820r⟩
  rcases witness810_meta with ⟨h810l, h810r⟩
  exact ⟨isAdmissible_witness809, isAdmissible_witness820, isAdmissible_witness810,
         fun i _ => witness810_eq_trim5 i,
         h809l, h809r, h809c, h820l, h820r, h810l, h810r,
         fun _ h1 hle hodd => hasAdmissible_odd_le_809 h1 hle hodd,
         fun _ h2 hle heven => hasAdmissible_even_le_820 h2 hle heven,
         fun _ h1 hle => hasAdmissible_le_810 h1 hle⟩

/-- **Theorem 1.2** (Reduction to length 811):
    every integer length `1 ≤ n ≤ 810` admits an admissible palindromic `(3, 29)` coloring.
    Consequently, if length 811 admits no admissible palindromic `(3, 29)` coloring, then:
    (i) no odd length `n ≥ 811` is admissible and the largest admissible odd length is `809`; and
    (ii) the first palindromic van der Waerden threshold for `(3, 29)` is `p = 810`. -/
theorem theorem_1_2 :
    (∀ n : ℕ, 1 ≤ n → n ≤ 810 → HasAdmissible n) ∧
    (¬ HasAdmissible 811 →
      (∀ n : ℕ, 811 ≤ n → Odd n → ¬ HasAdmissible n) ∧
      IsGreatest {n : ℕ | Odd n ∧ HasAdmissible n} 809 ∧
      IsFirstThreshold 810) := by
  refine ⟨fun _ h1 hle => hasAdmissible_le_810 h1 hle, ?_⟩
  intro hno811
  have hodd_fail : ∀ n : ℕ, 811 ≤ n → Odd n → ¬ HasAdmissible n := by
    intro n hge hodd
    rcases hodd with ⟨k, rfl⟩
    exact not_hasAdmissible_of_ge_of_parity (by omega) hge (by omega) hno811
  refine ⟨hodd_fail,
          ⟨⟨⟨404, by omega⟩, ⟨witness809, isAdmissible_witness809⟩⟩, ?_⟩,
          ⟨fun n h1 hle => hasAdmissible_le_810 h1 hle, ?_⟩⟩
  · rintro n ⟨hodd, hadm⟩
    by_contra hgt
    have hge : 811 ≤ n := by
      rcases hodd with ⟨k, rfl⟩
      omega
    exact hodd_fail n hge hodd hadm
  · intro m hm
    by_contra hgt
    exact hno811 (hm 811 (by omega) (by omega))

/-- **Proposition 3.1** (exact encoding bijection): for every `n : ℕ` (in particular `n = 811`),
    truth assignments satisfying `phiCNF n` are in bijection with admissible palindromic
    `(3, 29)` colorings of `{1, ..., n}` via `w_i = red ↔ τ(X_i) = true`. -/
theorem proposition_3_1_bijection (n : ℕ) :
    ∃ e : {τ : Fin n → Bool // CNF.Satisfies τ (phiCNF n)} ≃
          {w : Coloring n // IsAdmissible n w},
      ∀ (τ : Fin n → Bool) (hτ : CNF.Satisfies τ (phiCNF n)) (i : Fin n),
        (e ⟨τ, hτ⟩).val i = if τ i then Color.red else Color.blue := by
  exact ⟨phiCNFEquiv n, fun _ _ _ => rfl⟩

/-- **Proposition 3.1** and **Table 2** (clause widths and counts): for every `n`, clauses in
    Families 1, 2, and 3 have widths 2, 3, and 29 respectively; and `phiCNF 811` has
    `810 + 164,025 + 11,340 = 176,175` clauses. -/
theorem proposition_3_1_counts :
    (∀ n : ℕ, ∀ c ∈ symClauses n, c.length = 2) ∧
    (∀ n : ℕ, ∀ c ∈ redAP3Clauses n, c.length = 3) ∧
    (∀ n : ℕ, ∀ c ∈ blueAP29Clauses n, c.length = 29) ∧
    (symClauses 811).length = 810 ∧
    (redAP3Clauses 811).length = 164025 ∧
    (blueAP29Clauses 811).length = 11340 ∧
    (phiCNF 811).length = 176175 := by
  rcases phiCNF_811_counts with ⟨a1, a2, a3, a4⟩
  exact ⟨symClauses_width, redAP3Clauses_width, blueAP29Clauses_width, a1, a2, a3, a4⟩

/-- **Proposition 3.2** (Forced blue center for odd length 811): `Φ_{811} ∧ X_{406}` is
    unsatisfiable, and equivalently every admissible palindromic `(3, 29)` coloring of length 811
    colors position 406 (0-based index 405) blue. -/
theorem proposition_3_2 :
    ¬ CNF.Satisfiable ((phiCNF 811).withCube [centerLit811]) ∧
    ∀ w : Coloring 811, IsAdmissible 811 w → w (405 : Fin 811) = Color.blue := by
  exact ⟨not_satisfiable_phiCNF_811_centerRed, fun _ hw => center_blue_of_isAdmissible_811 hw⟩

/-- **Section 4.1(b)** (Cube-and-Conquer binary decision partition soundness): every complete binary
    decision tree `T : CubeTree n` has exact rational path-length weight sum `∑_L 2^{-|L|} = 1`,
    every truth assignment satisfies a unique terminal leaf cube of `T`, and if every terminal leaf
    formula `φ.withCube L` is unsatisfiable then `φ` is unsatisfiable. -/
theorem cube_tree_partition_sound (n : ℕ) (T : CubeTree n) :
    cubesMeasure T.leaves = 1 ∧
    (∀ τ : Fin n → Bool, ∃! i : Fin T.leaves.length, CubeSat τ (T.leaves.get i)) ∧
    (∀ φ : CNF n, (∀ L ∈ T.leaves, ¬ CNF.Satisfiable (φ.withCube L)) → ¬ CNF.Satisfiable φ) := by
  exact ⟨cubeTree_measure_eq_one T,
         fun τ => cubeTree_exists_unique_leaf T τ,
         fun φ h => unsat_of_cubeTree φ T h⟩

/-- **Section 4.1(c)** (RUP refutation soundness): every CNF formula `φ` admitting a valid RUP
    refutation is unsatisfiable, and if every terminal leaf formula of a complete binary decision
    tree `T` admits a valid RUP refutation then `φ` is unsatisfiable. -/
theorem rup_refutation_sound (n : ℕ) (φ : CNF n) :
    (∀ π : List (Clause n), ValidRupRefutation φ π → ¬ CNF.Satisfiable φ) ∧
    (∀ T : CubeTree n,
      (∀ L ∈ T.leaves, ∃ π : List (Clause n), ValidRupRefutation (φ.withCube L) π) →
      ¬ CNF.Satisfiable φ) := by
  exact ⟨fun _ h => rupRefutation_sound h,
         fun T h => unsat_of_cubeTree_rupRefuted φ T h⟩

/-- **Section 4.1(a)** and **Table 3** (Arithmetic consistency identities for the printed
    Section 4.1(a) and Table 3 totals of `mirror-811.cnf`): ground natural-number checks for the
    62,641 refinements (`62,581` of 16 children + `56` of 15 + `2` of 14 + `2` of 13), 1,002,190
    child cubes, 940,573 terminal leaves, 1,003,214 ledger records, 939,549 / 940,572 binary branch
    nodes, the arithmetic identity `10 + 11 * 4 = 54` giving the reported upper bound of 54 assumed
    literals, and the three count-column sums of Table 3. -/
theorem refinement_counts_811 :
    62581 + 56 + 2 + 2 = 62641 ∧
    62581 * 16 + 56 * 15 + 2 * 14 + 2 * 13 = 1002190 ∧
    1024 + (1002190 - 62641) = 940573 ∧
    62641 + 940573 = 1003214 ∧
    940573 - 1024 = 939549 ∧
    940573 - 1 = 940572 ∧
    10 + 11 * 4 = 54 ∧
    (table3Rows811.map fun r => r.2.1).sum = 1024 ∧
    (table3Rows811.map fun r => r.2.2.1).sum = 940573 ∧
    (table3Rows811.map fun r => r.2.2.2).sum = 62641 :=
  PalindromicVDW.refinement_counts_811

/-- **Corollary 4.1** (First palindromic van der Waerden threshold for `(3, 29)`):
    given the externally LRAT-verified unsatisfiability check `h811 : ¬ CNF.Satisfiable (phiCNF 811)`
    (computer check of `mirror-811.cnf`, Section 4), length 811 admits no admissible palindromic
    `(3, 29)` coloring, and hence:
    (i) every `1 ≤ n ≤ 810` is admissible, no odd `n ≥ 811` is admissible, and the largest
    admissible odd length for palindromic `(3, 29)` colorings is `809`; and
    (ii) the first palindromic van der Waerden threshold for `(3, 29)` is `p = 810`. -/
theorem corollary_4_1
    (h811 : ¬ CNF.Satisfiable (phiCNF 811)) :
    ¬ HasAdmissible 811 ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 810 → HasAdmissible n) ∧
    (∀ n : ℕ, 811 ≤ n → Odd n → ¬ HasAdmissible n) ∧
    IsGreatest {n : ℕ | Odd n ∧ HasAdmissible n} 809 ∧
    IsFirstThreshold 810 := by
  have hno811 : ¬ HasAdmissible 811 := fun h => h811 ((satisfiable_phiCNF_iff 811).mpr h)
  rcases theorem_1_2 with ⟨hle810, hred⟩
  rcases hred hno811 with ⟨hodd_fail, hmaxOdd, hfirst⟩
  exact ⟨hno811, hle810, hodd_fail, hmaxOdd, hfirst⟩

/-- **Corollary 4.1 (Cube-and-Conquer + RUP form)**:
    given a complete binary decision tree `T811 : CubeTree 811` whose terminal leaf formulas
    `(phiCNF 811).withCube L` each have a valid RUP refutation (modeling the pure-RUP
    `LRAT-Trim --forward --rup` verification used for all 940,573 leaves of `mirror-811.cnf` in
    Section 4.1(c)), length 811 admits no admissible palindromic `(3, 29)` coloring, the largest
    admissible odd length is `809`, and the first palindromic van der Waerden threshold is
    `p = 810`. -/
theorem corollary_4_1_of_cube_rup
    (T811 : CubeTree 811)
    (hT811 : ∀ L ∈ T811.leaves, ∃ π : List (Clause 811), ValidRupRefutation ((phiCNF 811).withCube L) π) :
    ¬ HasAdmissible 811 ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 810 → HasAdmissible n) ∧
    (∀ n : ℕ, 811 ≤ n → Odd n → ¬ HasAdmissible n) ∧
    IsGreatest {n : ℕ | Odd n ∧ HasAdmissible n} 809 ∧
    IsFirstThreshold 810 :=
  corollary_4_1 (unsat_of_cubeTree_rupRefuted (phiCNF 811) T811 hT811)

/-- Non-vacuity witness for `ValidRupRefutation`: `(phiCNF 811).withCube [centerLit811]` admits
    an explicit valid RUP refutation in Lean. -/
theorem nonvacuity_center_rup :
    ∃ π : List (Clause 811), ValidRupRefutation ((phiCNF 811).withCube [centerLit811]) π :=
  exists_rupRefutation_center811

end PalindromicVDW.Paper
