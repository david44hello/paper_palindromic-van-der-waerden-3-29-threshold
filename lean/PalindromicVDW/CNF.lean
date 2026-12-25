-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import PalindromicVDW.Defs

/-!
# Canonical Propositional CNF Encoding of Palindromic (3, 29) Colorings (Section 3)

Proves:
- Proposition 3.1: for every `n`, truth assignments satisfying `phiCNF n` are in bijection with
  admissible palindromic `(3, 29)` colorings of `{1, ..., n}`, and computes the exact clause widths
  and family counts of `phiCNF 811` (176,175 clauses).
- Proposition 3.2: `phiCNF 811` augmented with `X_{406}` is unsatisfiable; equivalently, every
  admissible palindromic `(3, 29)` coloring of length 811 colors position 406 blue.
-/

@[expose] public section

namespace PalindromicVDW

/-- Convert a Boolean truth assignment (`true = red`, `false = blue`) to a coloring. -/
def assignToColoring {n : ℕ} (τ : Fin n → Bool) : Coloring n :=
  fun i => if τ i then Color.red else Color.blue

/-- Convert a coloring to a Boolean truth assignment (`red = true`, `blue = false`). -/
def coloringToAssign {n : ℕ} (w : Coloring n) : Fin n → Bool :=
  fun i => decide (w i = Color.red)

theorem assignToColoring_coloringToAssign {n : ℕ} (w : Coloring n) :
    assignToColoring (coloringToAssign w) = w := by
  funext i
  cases h : w i <;> simp [assignToColoring, coloringToAssign, h]

theorem coloringToAssign_assignToColoring {n : ℕ} (τ : Fin n → Bool) :
    coloringToAssign (assignToColoring τ) = τ := by
  funext i
  cases h : τ i <;> simp [assignToColoring, coloringToAssign, h]

private theorem mem_symClauses_of_lt {n i : ℕ} (hi : i < n / 2) :
    [⟨⟨i, by omega⟩, false⟩, ⟨⟨n - 1 - i, by omega⟩, true⟩] ∈ symClauses n ∧
    [⟨⟨i, by omega⟩, true⟩, ⟨⟨n - 1 - i, by omega⟩, false⟩] ∈ symClauses n := by
  have h1 : i < n := by omega
  have h2 : n - 1 - i < n := by omega
  constructor
  · rw [symClauses, List.mem_flatMap]
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    simp [h1, h2]
  · rw [symClauses, List.mem_flatMap]
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    simp [h1, h2]

theorem satisfies_symClauses_iff {n : ℕ} (τ : Fin n → Bool) :
    CNF.Satisfies τ (symClauses n) ↔ IsPalindromic (assignToColoring τ) := by
  constructor
  · intro hsat i j hij
    simp only [assignToColoring]
    have hEq : τ i = τ j := by
      rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
      · have hi : i.val < n / 2 := by omega
        have ⟨hc1, hc2⟩ := mem_symClauses_of_lt hi
        have hs1 := hsat _ hc1
        have hs2 := hsat _ hc2
        have hj : (⟨n - 1 - i.val, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        have hi' : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
        rw [hi', hj] at hs1 hs2
        simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false] at hs1 hs2
        cases hti : τ i <;> cases htj : τ j <;> simp_all
      · exact congrArg τ (Fin.ext heq)
      · have hj : j.val < n / 2 := by omega
        have ⟨hc1, hc2⟩ := mem_symClauses_of_lt hj
        have hs1 := hsat _ hc1
        have hs2 := hsat _ hc2
        have hi : (⟨n - 1 - j.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        have hj' : (⟨j.val, by omega⟩ : Fin n) = j := Fin.ext rfl
        rw [hj', hi] at hs1 hs2
        simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false] at hs1 hs2
        cases hti : τ i <;> cases htj : τ j <;> simp_all
    rw [hEq]
  · intro hpal c hc
    rw [symClauses, List.mem_flatMap] at hc
    rcases hc with ⟨i, hi, hc⟩
    rw [List.mem_range] at hi
    have h1 : i < n := by omega
    have h2 : n - 1 - i < n := by omega
    simp only [h1, h2, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hcol := hpal ⟨i, h1⟩ ⟨n - 1 - i, h2⟩ (by dsimp; omega)
    have hbool : τ ⟨i, h1⟩ = τ ⟨n - 1 - i, h2⟩ := by
      simp only [assignToColoring] at hcol
      cases hti : τ ⟨i, h1⟩ <;> cases htj : τ ⟨n - 1 - i, h2⟩ <;> simp_all
    rcases hc with rfl | rfl
    · simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false, hbool]
      cases τ ⟨n - 1 - i, h2⟩ <;> rfl
    · simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false, hbool]
      cases τ ⟨n - 1 - i, h2⟩ <;> rfl

theorem mem_redAP3Clauses_of_bounds {n a d : ℕ} (hd : 1 ≤ d) (h2 : a + 2 * d < n) :
    [⟨⟨a, by omega⟩, false⟩, ⟨⟨a + d, by omega⟩, false⟩, ⟨⟨a + 2 * d, h2⟩, false⟩] ∈
      redAP3Clauses n := by
  rw [redAP3Clauses, List.mem_flatMap]
  refine ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]
  have hd_eq : d - 1 + 1 = d := by omega
  refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
  have h0 : a < n := by omega
  have h1 : a + d < n := by omega
  simp [hd_eq, h0, h1, h2]

theorem satisfies_redAP3Clauses_iff {n : ℕ} (τ : Fin n → Bool) :
    CNF.Satisfies τ (redAP3Clauses n) ↔ ¬ HasRedAP3 (assignToColoring τ) := by
  constructor
  · intro hsat ⟨a, d, hd, h0, h1, h2, hr0, hr1, hr2⟩
    have hc := mem_redAP3Clauses_of_bounds hd h2
    have hs := hsat _ hc
    simp only [assignToColoring] at hr0 hr1 hr2
    have ht0 : τ ⟨a, h0⟩ = true := by cases h : τ ⟨a, h0⟩ <;> simp_all
    have ht1 : τ ⟨a + d, h1⟩ = true := by cases h : τ ⟨a + d, h1⟩ <;> simp_all
    have ht2 : τ ⟨a + 2 * d, h2⟩ = true := by cases h : τ ⟨a + 2 * d, h2⟩ <;> simp_all
    simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false] at hs
    rw [ht0, ht1, ht2] at hs
    simp at hs
  · intro hno c hc
    rw [redAP3Clauses, List.mem_flatMap] at hc
    rcases hc with ⟨d0, hd0, hc⟩
    rw [List.mem_range] at hd0
    rw [List.mem_flatMap] at hc
    rcases hc with ⟨a, ha, hc⟩
    rw [List.mem_range] at ha
    set d := d0 + 1
    have h0 : a < n := by omega
    have h1 : a + d < n := by omega
    have h2 : a + 2 * d < n := by omega
    simp only [h0, h1, h2, ↓reduceDIte, List.mem_singleton] at hc
    subst hc
    simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false]
    cases ht0 : τ ⟨a, h0⟩
    · simp
    · cases ht1 : τ ⟨a + d, h1⟩
      · simp
      · cases ht2 : τ ⟨a + 2 * d, h2⟩
        · simp
        · exfalso
          exact hno ⟨a, d, by omega, h0, h1, h2,
            by simp [assignToColoring, ht0],
            by simp [assignToColoring, ht1],
            by simp [assignToColoring, ht2]⟩

theorem mem_blueAP29Clauses_of_bounds {n a d : ℕ} (hd : 1 ≤ d) (h28 : a + 28 * d < n) :
    blueAP29Clause n a d ∈ blueAP29Clauses n := by
  rw [blueAP29Clauses, List.mem_flatMap]
  refine ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_flatMap]
  have hd_eq : d - 1 + 1 = d := by omega
  refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
  simp [hd_eq, h28]

private theorem eval_blueAP29Clause_iff {n a d : ℕ} (τ : Fin n → Bool) (h28 : a + 28 * d < n) :
    Clause.eval τ (blueAP29Clause n a d) = true ↔
      ∃ (j : ℕ), j < 29 ∧ ∃ (h : a + j * d < n), τ ⟨a + j * d, h⟩ = true := by
  simp only [Clause.eval, blueAP29Clause, List.any_eq_true, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨l, ⟨j, hj, hl⟩, hev⟩
    have hlt : a + j * d < n := by
      have : j * d ≤ 28 * d := Nat.mul_le_mul_right d (by omega)
      omega
    simp only [hlt, ↓reduceDIte, List.mem_singleton] at hl
    subst hl
    exact ⟨j, hj, hlt, by simpa [Lit.eval] using hev⟩
  · rintro ⟨j, hj, hlt, htrue⟩
    refine ⟨⟨⟨a + j * d, hlt⟩, true⟩, ⟨j, hj, ?_⟩, by simpa [Lit.eval] using htrue⟩
    simp [hlt]

theorem satisfies_blueAP29Clauses_iff {n : ℕ} (τ : Fin n → Bool) :
    CNF.Satisfies τ (blueAP29Clauses n) ↔ ¬ HasBlueAP29 (assignToColoring τ) := by
  constructor
  · intro hsat ⟨a, d, hd, h28, hbl⟩
    have hc := mem_blueAP29Clauses_of_bounds hd h28
    have hs := (eval_blueAP29Clause_iff τ h28).mp (hsat _ hc)
    rcases hs with ⟨j, hj, hlt, htrue⟩
    have hcol := hbl j hj hlt
    simp [assignToColoring, htrue] at hcol
  · intro hno c hc
    rw [blueAP29Clauses, List.mem_flatMap] at hc
    rcases hc with ⟨d0, hd0, hc⟩
    rw [List.mem_range] at hd0
    rw [List.mem_flatMap] at hc
    rcases hc with ⟨a, ha, hc⟩
    rw [List.mem_range] at ha
    set d := d0 + 1
    have h28 : a + 28 * d < n := by omega
    simp only [h28, ↓reduceIte, List.mem_singleton] at hc
    subst hc
    rw [eval_blueAP29Clause_iff τ h28]
    by_contra hnone
    apply hno
    refine ⟨a, d, by omega, h28, ?_⟩
    intro j hj hlt
    have hfalse : τ ⟨a + j * d, hlt⟩ = false := by
      cases hval : τ ⟨a + j * d, hlt⟩
      · rfl
      · exfalso; exact hnone ⟨j, hj, hlt, hval⟩
    simp [assignToColoring, hfalse]

/-- Proposition 3.1 (satisfaction equivalence): `τ` satisfies `phiCNF n` iff `assignToColoring τ`
    is an admissible palindromic `(3, 29)` coloring of `{1, ..., n}`. -/
theorem satisfies_phiCNF_iff {n : ℕ} (τ : Fin n → Bool) :
    CNF.Satisfies τ (phiCNF n) ↔ IsAdmissible n (assignToColoring τ) := by
  have happ : CNF.Satisfies τ (phiCNF n) ↔
      CNF.Satisfies τ (symClauses n) ∧
      CNF.Satisfies τ (redAP3Clauses n) ∧
      CNF.Satisfies τ (blueAP29Clauses n) := by
    simp only [CNF.Satisfies, phiCNF, List.mem_append]
    constructor
    · intro h
      exact ⟨fun c hc => h c (Or.inl (Or.inl hc)),
             fun c hc => h c (Or.inl (Or.inr hc)),
             fun c hc => h c (Or.inr hc)⟩
    · rintro ⟨h1, h2, h3⟩ c ((hc | hc) | hc)
      · exact h1 c hc
      · exact h2 c hc
      · exact h3 c hc
  rw [happ, satisfies_symClauses_iff, satisfies_redAP3Clauses_iff, satisfies_blueAP29Clauses_iff]
  rfl

/-- Proposition 3.1 (exact encoding bijection): truth assignments satisfying `phiCNF n` are in
    bijection with admissible palindromic `(3, 29)` colorings of `{1, ..., n}`. -/
def phiCNFEquiv (n : ℕ) :
    {τ : Fin n → Bool // CNF.Satisfies τ (phiCNF n)} ≃
      {w : Coloring n // IsAdmissible n w} where
  toFun := fun ⟨τ, hτ⟩ => ⟨assignToColoring τ, (satisfies_phiCNF_iff τ).mp hτ⟩
  invFun := fun ⟨w, hw⟩ =>
    ⟨coloringToAssign w,
      (satisfies_phiCNF_iff (coloringToAssign w)).mpr (by rwa [assignToColoring_coloringToAssign])⟩
  left_inv := fun ⟨τ, _⟩ => Subtype.ext (coloringToAssign_assignToColoring τ)
  right_inv := fun ⟨w, _⟩ => Subtype.ext (assignToColoring_coloringToAssign w)

/-- `phiCNF n` is satisfiable iff length `n` admits an admissible palindromic `(3, 29)` coloring. -/
theorem satisfiable_phiCNF_iff (n : ℕ) : CNF.Satisfiable (phiCNF n) ↔ HasAdmissible n := by
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨assignToColoring τ, (satisfies_phiCNF_iff τ).mp hτ⟩
  · rintro ⟨w, hw⟩
    exact ⟨coloringToAssign w,
      (satisfies_phiCNF_iff (coloringToAssign w)).mpr (by rwa [assignToColoring_coloringToAssign])⟩

/-! ### Exact clause widths and family counts (Proposition 3.1 & Table 2) -/

private theorem length_flatMap_eq_sum {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun x => (f x).length).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem sum_map_const (l : List ℕ) (k : ℕ) :
    (l.map fun _ => k).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem symClauses_width (n : ℕ) : ∀ c ∈ symClauses n, c.length = 2 := by
  intro c hc
  rw [symClauses, List.mem_flatMap] at hc
  rcases hc with ⟨i, hi, hc⟩
  rw [List.mem_range] at hi
  have h1 : i < n := by omega
  have h2 : n - 1 - i < n := by omega
  simp only [h1, h2, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

theorem redAP3Clauses_width (n : ℕ) : ∀ c ∈ redAP3Clauses n, c.length = 3 := by
  intro c hc
  rw [redAP3Clauses, List.mem_flatMap] at hc
  rcases hc with ⟨d0, hd0, hc⟩
  rw [List.mem_range] at hd0
  rw [List.mem_flatMap] at hc
  rcases hc with ⟨a, ha, hc⟩
  rw [List.mem_range] at ha
  have h0 : a < n := by omega
  have h1 : a + (d0 + 1) < n := by omega
  have h2 : a + 2 * (d0 + 1) < n := by omega
  simp only [h0, h1, h2, ↓reduceDIte, List.mem_singleton] at hc
  subst hc
  rfl

theorem blueAP29Clause_length {n a d : ℕ} (h28 : a + 28 * d < n) :
    (blueAP29Clause n a d).length = 29 := by
  rw [blueAP29Clause, length_flatMap_eq_sum]
  have hmap : ((List.range 29).map fun j =>
      (if h : a + j * d < n then [⟨⟨a + j * d, h⟩, true⟩] else ([] : List (Lit n))).length) =
      (List.range 29).map fun _ => 1 := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    have hlt : a + j * d < n := by
      have : j * d ≤ 28 * d := Nat.mul_le_mul_right d (by omega)
      omega
    simp [hlt]
  rw [hmap, sum_map_const, List.length_range, Nat.mul_one]

theorem blueAP29Clauses_width (n : ℕ) : ∀ c ∈ blueAP29Clauses n, c.length = 29 := by
  intro c hc
  rw [blueAP29Clauses, List.mem_flatMap] at hc
  rcases hc with ⟨d0, hd0, hc⟩
  rw [List.mem_range] at hd0
  rw [List.mem_flatMap] at hc
  rcases hc with ⟨a, ha, hc⟩
  rw [List.mem_range] at ha
  have h28 : a + 28 * (d0 + 1) < n := by omega
  simp only [h28, ↓reduceIte, List.mem_singleton] at hc
  subst hc
  exact blueAP29Clause_length h28

theorem length_symClauses (n : ℕ) : (symClauses n).length = 2 * (n / 2) := by
  rw [symClauses, length_flatMap_eq_sum]
  have hmap : ((List.range (n / 2)).map fun i =>
      (if h1 : i < n then
        if h2 : n - 1 - i < n then
          [([⟨⟨i, h1⟩, false⟩, ⟨⟨n - 1 - i, h2⟩, true⟩] : Clause n),
           [⟨⟨i, h1⟩, true⟩,  ⟨⟨n - 1 - i, h2⟩, false⟩]]
        else []
      else []).length) = (List.range (n / 2)).map fun _ => 2 := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have h1 : i < n := by omega
    have h2 : n - 1 - i < n := by omega
    simp [h1, h2]
  rw [hmap, sum_map_const, List.length_range, Nat.mul_comm]

theorem length_redAP3Clauses (n : ℕ) :
    (redAP3Clauses n).length =
      ((List.range ((n - 1) / 2)).map fun d0 => n - 2 * (d0 + 1)).sum := by
  rw [redAP3Clauses, length_flatMap_eq_sum]
  congr 1
  apply List.map_congr_left
  intro d0 hd0
  rw [List.mem_range] at hd0
  rw [length_flatMap_eq_sum]
  have hinner : ((List.range (n - 2 * (d0 + 1))).map fun a =>
      (if h0 : a < n then
        if h1 : a + (d0 + 1) < n then
          if h2 : a + 2 * (d0 + 1) < n then
            [([⟨⟨a, h0⟩, false⟩, ⟨⟨a + (d0 + 1), h1⟩, false⟩, ⟨⟨a + 2 * (d0 + 1), h2⟩, false⟩] :
              Clause n)]
          else []
        else []
      else []).length) = (List.range (n - 2 * (d0 + 1))).map fun _ => 1 := by
    apply List.map_congr_left
    intro a ha
    rw [List.mem_range] at ha
    have h0 : a < n := by omega
    have h1 : a + (d0 + 1) < n := by omega
    have h2 : a + 2 * (d0 + 1) < n := by omega
    simp [h0, h1, h2]
  rw [hinner, sum_map_const, List.length_range, Nat.mul_one]

theorem length_blueAP29Clauses (n : ℕ) :
    (blueAP29Clauses n).length =
      ((List.range ((n - 1) / 28)).map fun d0 => n - 28 * (d0 + 1)).sum := by
  rw [blueAP29Clauses, length_flatMap_eq_sum]
  congr 1
  apply List.map_congr_left
  intro d0 hd0
  rw [List.mem_range] at hd0
  rw [length_flatMap_eq_sum]
  have hinner : ((List.range (n - 28 * (d0 + 1))).map fun a =>
      (if a + 28 * (d0 + 1) < n then [blueAP29Clause n a (d0 + 1)] else ([] : CNF n)).length) =
      (List.range (n - 28 * (d0 + 1))).map fun _ => 1 := by
    apply List.map_congr_left
    intro a ha
    rw [List.mem_range] at ha
    have h28 : a + 28 * (d0 + 1) < n := by omega
    simp [h28]
  rw [hinner, sum_map_const, List.length_range, Nat.mul_one]

private theorem sum_range_sub_two_mul (n : ℕ) :
    ∀ m : ℕ, 2 * m ≤ n →
      ((List.range m).map fun d0 => n - 2 * (d0 + 1)).sum = m * (n - m - 1)
  | 0, _ => by simp
  | m + 1, hm => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      sum_range_sub_two_mul n m (by omega)]
    have hsub1 : n - (m + 1) - 1 = n - m - 2 := by omega
    have hsub2 : n - m - 1 = (n - m - 2) + 1 := by omega
    rw [hsub1, hsub2, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega

theorem phiCNF_811_counts :
    (symClauses 811).length = 810 ∧
    (redAP3Clauses 811).length = 164025 ∧
    (blueAP29Clauses 811).length = 11340 ∧
    (phiCNF 811).length = 176175 := by
  have h1 : (symClauses 811).length = 810 := by rw [length_symClauses]
  have h2 : (redAP3Clauses 811).length = 164025 := by
    rw [length_redAP3Clauses, sum_range_sub_two_mul 811 ((811 - 1) / 2) (by omega)]
  have h3 : (blueAP29Clauses 811).length = 11340 := by rw [length_blueAP29Clauses]; decide
  refine ⟨h1, h2, h3, ?_⟩
  simp only [phiCNF, List.length_append, h1, h2, h3]

/-! ### Proposition 3.2: Forced blue center for odd length 811 -/

/-- Proposition 3.2 (CNF form): `Φ_{811} ∧ X_{406}` is unsatisfiable. -/
theorem not_satisfiable_phiCNF_811_centerRed :
    ¬ CNF.Satisfiable ((phiCNF 811).withCube [centerLit811]) := by
  rintro ⟨τ, hsat⟩
  have hphi : CNF.Satisfies τ (phiCNF 811) :=
    fun c hc => hsat c (List.mem_append_left _ hc)
  have hunit : Clause.eval τ [centerLit811] = true :=
    hsat [centerLit811] (List.mem_append_right _ (by simp))
  have hcenter : τ (405 : Fin 811) = true := by
    simpa [Clause.eval, Lit.eval, centerLit811] using hunit
  have hadm := (satisfies_phiCNF_iff τ).mp hphi
  rcases hadm with ⟨hpal, hred, hblue⟩
  apply hblue
  refine ⟨0, 1, by omega, by omega, ?_⟩
  intro j hj hlt
  have hidx_eq : (⟨0 + j * 1, hlt⟩ : Fin 811) = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx_eq]
  have hval : τ ⟨j, by omega⟩ = false := by
    cases h : τ ⟨j, by omega⟩
    · rfl
    · exfalso
      set d := 405 - j
      have hsym := hpal ⟨j, by omega⟩ ⟨810 - j, by omega⟩ (by dsimp; omega)
      have hsym_true : τ ⟨810 - j, by omega⟩ = true := by
        simp only [assignToColoring, h] at hsym
        cases h' : τ ⟨810 - j, by omega⟩ <;> simp_all
      apply hred
      refine ⟨j, d, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
      · simp [assignToColoring, h]
      · have heq : (⟨j + d, by omega⟩ : Fin 811) = (405 : Fin 811) := Fin.ext (by dsimp; omega)
        simp [assignToColoring, heq, hcenter]
      · have heq : (⟨j + 2 * d, by omega⟩ : Fin 811) = ⟨810 - j, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp [assignToColoring, heq, hsym_true]
  simp [assignToColoring, hval]

/-- Proposition 3.2 (coloring form): every admissible palindromic `(3, 29)` coloring of length 811
    colors the center position 406 (0-based index 405) blue. -/
theorem center_blue_of_isAdmissible_811 {w : Coloring 811} (hw : IsAdmissible 811 w) :
    w (405 : Fin 811) = Color.blue := by
  cases h : w (405 : Fin 811)
  · exfalso
    apply not_satisfiable_phiCNF_811_centerRed
    refine ⟨coloringToAssign w, ?_⟩
    intro c hc
    rw [CNF.withCube, List.mem_append] at hc
    rcases hc with hc | hc
    · exact ((satisfies_phiCNF_iff (coloringToAssign w)).mpr
        (by rwa [assignToColoring_coloringToAssign])) c hc
    · simp only [List.mem_map, List.mem_singleton] at hc
      rcases hc with ⟨l, rfl, rfl⟩
      simp [Clause.eval, Lit.eval, centerLit811, coloringToAssign, h]
  · rfl

end PalindromicVDW
