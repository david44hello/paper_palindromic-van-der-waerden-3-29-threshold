-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Bounds.Defs

/-!
# Definitions for Palindromic van der Waerden Colorings (3, 29)

All definitions used by the compared theorems in `PalindromicVDW.Paper` and
`RegistryChallenge.lean`. Indexing convention: `i : Fin n` encodes the 1-based position
`i.val + 1` in `{1, ..., n}`, so reflection pairs `i, j : Fin n` with `i.val + j.val + 1 = n`.
-/

@[expose] public section

namespace PalindromicVDW

/-- Red–blue color palette for `{1, ..., n}`. -/
inductive Color : Type
  | red
  | blue
  deriving DecidableEq, Repr

/-- A red–blue coloring of `{1, ..., n}` (0-based index `i : Fin n` encodes position `i.val + 1`). -/
abbrev Coloring (n : ℕ) : Type := Fin n → Color

/-- A coloring is palindromic if reflected positions `i, j : Fin n` (`i.val + j.val + 1 = n`,
    equivalently 1-based `I + J = n + 1`) receive the same color. -/
def IsPalindromic {n : ℕ} (w : Coloring n) : Prop :=
  ∀ (i j : Fin n), i.val + j.val + 1 = n → w i = w j

/-- A coloring contains a monochromatic red 3-term arithmetic progression `a, a + d, a + 2d`
    with positive step `d ≥ 1`. -/
def HasRedAP3 {n : ℕ} (w : Coloring n) : Prop :=
  ∃ (a d : ℕ), 1 ≤ d ∧
    ∃ (h0 : a < n) (h1 : a + d < n) (h2 : a + 2 * d < n),
      w ⟨a, h0⟩ = Color.red ∧ w ⟨a + d, h1⟩ = Color.red ∧ w ⟨a + 2 * d, h2⟩ = Color.red

/-- A coloring contains a monochromatic blue 29-term arithmetic progression `a + j*d`
    (`0 ≤ j < 29`) with positive step `d ≥ 1`. -/
def HasBlueAP29 {n : ℕ} (w : Coloring n) : Prop :=
  ∃ (a d : ℕ), 1 ≤ d ∧ a + 28 * d < n ∧
    ∀ (j : ℕ), j < 29 → ∀ (h : a + j * d < n), w ⟨a + j * d, h⟩ = Color.blue

/-- A coloring of `{1, ..., n}` is admissible for `(3, 29)` if it is palindromic and contains
    neither a red 3-term AP nor a blue 29-term AP (Definition 1.1). -/
def IsAdmissible (n : ℕ) (w : Coloring n) : Prop :=
  IsPalindromic w ∧ ¬ HasRedAP3 w ∧ ¬ HasBlueAP29 w

/-- Length `n` admits an admissible palindromic `(3, 29)` coloring. -/
def HasAdmissible (n : ℕ) : Prop :=
  ∃ w : Coloring n, IsAdmissible n w

/-- The first palindromic van der Waerden threshold `p` for `(3, 29)`: the largest nonnegative
    integer `p` such that every length `1 ≤ n ≤ p` admits an admissible coloring
    (Definition 1.1). -/
def IsFirstThreshold (p : ℕ) : Prop :=
  IsGreatest {m : ℕ | ∀ n : ℕ, 1 ≤ n → n ≤ m → HasAdmissible n} p

/-- Trimming one position from each end of a length-`n` coloring (intended for `n ≥ 3`; returns
    the empty coloring when `n ≤ 2`), giving a coloring of length `n - 2` via `w'_j = w_{j+1}`
    (Lemma 2.1). -/
def trimColoring {n : ℕ} (w : Coloring n) : Coloring (n - 2) :=
  fun j => w ⟨j.val + 1, Nat.lt_of_succ_lt ((Nat.lt_sub_iff_add_lt (b := 2)).mp j.isLt)⟩

/-- Left-half red positions (1-based, `1 ≤ i ≤ ⌊809/2⌋ = 404`) of the published length-809
    admissible coloring (Table 1). -/
def leftReds809 : List ℕ :=
  [23, 44, 73, 87, 91, 98, 103, 120, 143, 160, 172, 185,
   186, 189, 197, 203, 214, 226, 230, 236, 259, 261, 265, 290,
   302, 306, 313, 323, 335, 348, 360, 363, 388, 389, 393]

/-- Left-half red positions (1-based, `1 ≤ i ≤ ⌊820/2⌋ = 410`) of the published length-820
    admissible coloring (Table 1). -/
def leftReds820 : List ℕ :=
  [14, 16, 17, 34, 50, 65, 67, 72, 75, 103, 108, 109, 124,
   137, 154, 161, 169, 180, 188, 195, 212, 225, 246, 256, 261, 283,
   299, 307, 314, 328, 335, 336, 348, 369, 391, 393, 399, 406]

/-- Left-half red positions (1-based, `1 ≤ i ≤ ⌊810/2⌋ = 405`) of the derived length-810
    admissible coloring obtained by shifting `leftReds820` down by 5 (Table 1). -/
def leftReds810 : List ℕ :=
  [9, 11, 12, 29, 45, 60, 62, 67, 70, 98, 103, 104, 119,
   132, 149, 156, 164, 175, 183, 190, 207, 220, 241, 251, 256, 278,
   294, 302, 309, 323, 330, 331, 343, 364, 386, 388, 394, 401]

/-- Palindromic coloring of length `n` determined by a list of 1-based left-half red positions:
    position `k = i.val + 1` is red iff `k` or `n + 1 - k = n - i.val` lies in `leftReds`. -/
def coloringFromLeftReds (n : ℕ) (leftReds : List ℕ) : Coloring n :=
  fun i =>
    if (i.val + 1) ∈ leftReds ∨ (n - i.val) ∈ leftReds then Color.red else Color.blue

/-- Published admissible coloring of length 809 (Table 1). -/
def witness809 : Coloring 809 := coloringFromLeftReds 809 leftReds809

/-- Published admissible coloring of length 820 (Table 1). -/
def witness820 : Coloring 820 := coloringFromLeftReds 820 leftReds820

/-- Derived admissible coloring of length 810 (Table 1). -/
def witness810 : Coloring 810 := coloringFromLeftReds 810 leftReds810

/-- Number of red positions in a length-`n` coloring. -/
def redCount {n : ℕ} (w : Coloring n) : ℕ :=
  ((List.finRange n).filter fun i => decide (w i = Color.red)).length

/-- A signed Boolean literal on variable `var : Fin n` (`pos = true` is `X_{var+1}`,
    `pos = false` is `¬ X_{var+1}`). -/
structure Lit (n : ℕ) where
  var : Fin n
  pos : Bool
  deriving DecidableEq, Repr

/-- Negation of a literal. -/
def Lit.neg {n : ℕ} (l : Lit n) : Lit n :=
  ⟨l.var, !l.pos⟩

/-- Evaluation of a literal under a truth assignment `τ : Fin n → Bool`. -/
def Lit.eval {n : ℕ} (τ : Fin n → Bool) (l : Lit n) : Bool :=
  if l.pos then τ l.var else !(τ l.var)

/-- A disjunctive clause of literals on `Fin n`. -/
abbrev Clause (n : ℕ) : Type := List (Lit n)

/-- A CNF formula on `Fin n` (conjunction of clauses). -/
abbrev CNF (n : ℕ) : Type := List (Clause n)

/-- Evaluation of a clause under a truth assignment `τ`. -/
def Clause.eval {n : ℕ} (τ : Fin n → Bool) (c : Clause n) : Bool :=
  c.any (Lit.eval τ)

/-- Satisfaction of a CNF formula by a truth assignment `τ`. -/
def CNF.Satisfies {n : ℕ} (τ : Fin n → Bool) (φ : CNF n) : Prop :=
  ∀ c ∈ φ, Clause.eval τ c = true

/-- Satisfiability of a CNF formula. -/
def CNF.Satisfiable {n : ℕ} (φ : CNF n) : Prop :=
  ∃ τ : Fin n → Bool, CNF.Satisfies τ φ

/-- Family 1 of `Φ_n` (reflection symmetry, Section 3): for each `0 ≤ i < ⌊n/2⌋`
    (1-based `1 ≤ I ≤ ⌊n/2⌋`), both binary clauses `(¬ X_I ∨ X_{n+1-I})` and `(X_I ∨ ¬ X_{n+1-I})`. -/
def symClauses (n : ℕ) : CNF n :=
  (List.range (n / 2)).flatMap fun i =>
    if h1 : i < n then
      if h2 : n - 1 - i < n then
        [ [⟨⟨i, h1⟩, false⟩, ⟨⟨n - 1 - i, h2⟩, true⟩],
          [⟨⟨i, h1⟩, true⟩,  ⟨⟨n - 1 - i, h2⟩, false⟩] ]
      else []
    else []

/-- Family 2 of `Φ_n` (forbidden red 3-APs, Section 3): ordered by increasing step
    `d ∈ {1, ..., ⌊(n-1)/2⌋}` and increasing start `a ∈ {0, ..., n - 2d - 1}`, the ternary clause
    `¬ X_{a+1} ∨ ¬ X_{a+d+1} ∨ ¬ X_{a+2d+1}`. -/
def redAP3Clauses (n : ℕ) : CNF n :=
  (List.range ((n - 1) / 2)).flatMap fun d0 =>
    let d := d0 + 1
    (List.range (n - 2 * d)).flatMap fun a =>
      if h0 : a < n then
        if h1 : a + d < n then
          if h2 : a + 2 * d < n then
            [[⟨⟨a, h0⟩, false⟩, ⟨⟨a + d, h1⟩, false⟩, ⟨⟨a + 2 * d, h2⟩, false⟩]]
          else []
        else []
      else []

/-- For `a + 28 * d < n`, the 29-literal positive clause `X_{a+1} ∨ X_{a+d+1} ∨ ... ∨ X_{a+28d+1}`
    forbidding a blue 29-term AP starting at 0-based `a` with step `d`. -/
def blueAP29Clause (n a d : ℕ) : Clause n :=
  (List.range 29).flatMap fun j =>
    if h : a + j * d < n then [⟨⟨a + j * d, h⟩, true⟩] else []

/-- Family 3 of `Φ_n` (forbidden blue 29-APs, Section 3): ordered by increasing step
    `d ∈ {1, ..., ⌊(n-1)/28⌋}` and increasing start `a ∈ {0, ..., n - 28d - 1}`, the 29-literal
    clause `X_{a+1} ∨ X_{a+d+1} ∨ ... ∨ X_{a+28d+1}`. -/
def blueAP29Clauses (n : ℕ) : CNF n :=
  (List.range ((n - 1) / 28)).flatMap fun d0 =>
    let d := d0 + 1
    (List.range (n - 28 * d)).flatMap fun a =>
      if a + 28 * d < n then [blueAP29Clause n a d] else []

/-- Canonical CNF encoding `Φ_n` of admissible palindromic `(3, 29)` colorings of length `n`
    (Section 3). -/
def phiCNF (n : ℕ) : CNF n :=
  symClauses n ++ redAP3Clauses n ++ blueAP29Clauses n

/-- Positive literal `X_{406}` (0-based index `405`) for the center position of length 811. -/
def centerLit811 : Lit 811 :=
  ⟨(405 : Fin 811), true⟩

/-- Appending a cube of unit-clause assumptions `ℓ_1, ..., ℓ_m` to a CNF formula `φ`. -/
def CNF.withCube {n : ℕ} (φ : CNF n) (cube : List (Lit n)) : CNF n :=
  φ ++ cube.map fun l => [l]

/-- A truth assignment satisfies an assumption cube iff it satisfies every literal in the cube. -/
def CubeSat {n : ℕ} (τ : Fin n → Bool) (cube : List (Lit n)) : Prop :=
  ∀ l ∈ cube, Lit.eval τ l = true

/-- A complete binary decision tree of assumption cubes over `Fin n` (Section 4):
    each internal node branches on a variable `v : Fin n` into `+v` and `-v` subtrees. -/
inductive CubeTree (n : ℕ) : Type
  | leaf : CubeTree n
  | branch (v : Fin n) (posSub negSub : CubeTree n) : CubeTree n

/-- Terminal leaf cubes of a binary decision tree. -/
def CubeTree.leaves {n : ℕ} : CubeTree n → List (List (Lit n))
  | .leaf => [[]]
  | .branch v p neg =>
      (p.leaves.map fun L => ⟨v, true⟩ :: L) ++
      (neg.leaves.map fun L => ⟨v, false⟩ :: L)

/-- Rational path-length weight sum `∑_{L ∈ cubes} 2^{-|L|}` of a list of cubes (matching
    truth-assignment cover measure when branch variables along each path are distinct). -/
def cubesMeasure {n : ℕ} (cubes : List (List (Lit n))) : ℚ :=
  (cubes.map fun L => ((1 : ℚ) / 2) ^ L.length).sum

/-- Derivation of a unit-propagation conflict from CNF `φ` under assumed unit literals `units`. -/
inductive UnitPropConflict {n : ℕ} (φ : CNF n) : List (Lit n) → Prop
  | conflict {units : List (Lit n)} {d : Clause n}
      (hd : d ∈ φ) (hfalse : ∀ l ∈ d, l.neg ∈ units) :
      UnitPropConflict φ units
  | propagate {units : List (Lit n)} {d : Clause n} {u : Lit n}
      (hd : d ∈ φ) (hu : u ∈ d)
      (hrest : ∀ l ∈ d, l = u ∨ l.neg ∈ units)
      (hnext : UnitPropConflict φ (u :: units)) :
      UnitPropConflict φ units

/-- A clause `c` is a RUP (Reverse Unit Propagation) consequence of `φ` if assuming `¬ c`
    yields a unit-propagation conflict in `φ`. -/
def IsRupClause {n : ℕ} (φ : CNF n) (c : Clause n) : Prop :=
  UnitPropConflict φ (c.map Lit.neg)

/-- A valid RUP refutation of `φ`: a finite sequence of clauses, each RUP-implied by `φ`
    together with previously derived clauses, culminating in a formula containing the empty
    clause `[]`. -/
inductive ValidRupRefutation {n : ℕ} : CNF n → List (Clause n) → Prop
  | empty {φ : CNF n} (h : [] ∈ φ) : ValidRupRefutation φ []
  | step {φ : CNF n} {c : Clause n} {rest : List (Clause n)}
      (hrup : IsRupClause φ c)
      (hrest : ValidRupRefutation (c :: φ) rest) :
      ValidRupRefutation φ (c :: rest)

/-- Four integer columns `(k, root cubes, verified leaves, refinement events)` of Table 3 for
    `mirror-811.cnf` (Section 4.1, Table 3; proof sizes in GiB omitted). -/
def table3Rows811 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,   1,       1,      0),
   (1,  10,      10,      0),
   (2,  45,      45,      0),
   (3, 120,     120,      0),
   (4, 210,     735,     35),
   (5, 252,    6956,    447),
   (6, 210,   30669,   2031),
   (7, 120,  109747,   7309),
   (8,  45,  255482,  17030),
   (9,  10,  403236,  26884),
   (10,  1,  133572,   8905)]

end PalindromicVDW
