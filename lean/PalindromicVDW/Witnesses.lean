-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import PalindromicVDW.Defs
public import PalindromicVDW.Parity

/-!
# Kernel-Checked Admissible Witnesses for Lengths 809, 820, and 810 (Proposition 2.2)

Verifies directly in Lean's kernel (using only Lean's standard axioms, with no trusted compiler
reduction) that the Table 1 colorings `witness809` and `witness820` are admissible palindromic
`(3, 29)` colorings, that `witness810` is obtained from `witness820` by trimming 5 positions from
each end, and hence that every odd length `1 ≤ n ≤ 809`, every even length `2 ≤ n ≤ 820`, and
every positive length `1 ≤ n ≤ 810` admits an admissible coloring.
-/

@[expose] public section

namespace PalindromicVDW

/-- Every coloring defined by `coloringFromLeftReds` is palindromic. -/
theorem isPalindromic_coloringFromLeftReds (n : ℕ) (leftReds : List ℕ) :
    IsPalindromic (coloringFromLeftReds n leftReds) := by
  intro i j hij
  simp only [coloringFromLeftReds]
  have h1 : j.val + 1 = n - i.val := by omega
  have h2 : n - j.val = i.val + 1 := by omega
  rw [h1, h2]
  by_cases ha : (i.val + 1) ∈ leftReds <;> by_cases hb : (n - i.val) ∈ leftReds <;> simp [ha, hb]

/-- All 0-based red positions corresponding to a list of 1-based left-half red positions. -/
private def allReds0 (n : ℕ) (leftReds : List ℕ) : List ℕ :=
  (leftReds.map fun k => k - 1) ++ (leftReds.map fun k => n - k)

/-- Simple binary search tree over `ℕ` for fast kernel red-3-AP checks. -/
private inductive NatBST : Type
  | leaf : NatBST
  | node (val : ℕ) (left right : NatBST) : NatBST

private def NatBST.mem : NatBST → ℕ → Bool
  | .leaf, _ => false
  | .node v l r, x =>
    if x == v then true
    else if x < v then l.mem x
    else r.mem x

private def NatBST.build : ℕ → List ℕ → NatBST
  | 0, _ => .leaf
  | _, [] => .leaf
  | fuel + 1, xs =>
    let mid := xs.length / 2
    match xs.drop mid with
    | [] => .leaf
    | v :: hi => .node v (NatBST.build fuel (xs.take mid)) (NatBST.build fuel hi)

private def sortInsert (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: sortInsert x ys

private def insertionSort : List ℕ → List ℕ
  | [] => []
  | x :: xs => sortInsert x (insertionSort xs)

private def mkSortedReds (n : ℕ) (leftReds : List ℕ) : List ℕ :=
  insertionSort (allReds0 n leftReds)

private def mkRedBST (sorted : List ℕ) : NatBST :=
  NatBST.build (sorted.length + 1) sorted

private def isRedBool (n : ℕ) (leftReds : List ℕ) (x : ℕ) : Bool :=
  decide ((x + 1) ∈ leftReds ∨ (n - x) ∈ leftReds)

private theorem coloringFromLeftReds_eq_red_of_isRedBool {n : ℕ} {leftReds : List ℕ}
    {i : Fin n} (h : isRedBool n leftReds i.val = true) :
    coloringFromLeftReds n leftReds i = Color.red := by
  simp only [isRedBool, decide_eq_true_eq] at h
  simp [coloringFromLeftReds, h]

private theorem mem_allReds0_of_eq_red {n : ℕ} {leftReds : List ℕ}
    {i : Fin n} (h : coloringFromLeftReds n leftReds i = Color.red) :
    i.val ∈ allReds0 n leftReds := by
  simp only [coloringFromLeftReds] at h
  split at h
  · rename_i hor
    simp only [allReds0, List.mem_append, List.mem_map]
    rcases hor with hL | hR
    · left
      exact ⟨i.val + 1, hL, by omega⟩
    · right
      refine ⟨n - i.val, hR, ?_⟩
      have := i.isLt
      omega
  · cases h

private def noRedAP3Check (t : NatBST) (reds : List ℕ) : Bool :=
  reds.all fun x => reds.all fun y =>
    if x < y then !(t.mem (2 * y - x)) else true

private theorem noRedAP3_of_check {n : ℕ} {leftReds : List ℕ} (t : NatBST)
    (hcov : (allReds0 n leftReds).all t.mem = true)
    (hchk : noRedAP3Check t (allReds0 n leftReds) = true) :
    ¬ HasRedAP3 (coloringFromLeftReds n leftReds) := by
  rintro ⟨a, d, hd, h0, h1, h2, hr0, hr1, hr2⟩
  have ha : a ∈ allReds0 n leftReds := mem_allReds0_of_eq_red hr0
  have hb : a + d ∈ allReds0 n leftReds := mem_allReds0_of_eq_red hr1
  have hc : a + 2 * d ∈ allReds0 n leftReds := mem_allReds0_of_eq_red hr2
  have htc : t.mem (a + 2 * d) = true := List.all_eq_true.mp hcov (a + 2 * d) hc
  have h1' := List.all_eq_true.mp hchk a ha
  have h2' := List.all_eq_true.mp h1' (a + d) hb
  have hlt : a < a + d := by omega
  have heq : 2 * (a + d) - a = a + 2 * d := by omega
  simp only [hlt, ↓reduceIte, heq, htc, Bool.not_true, Bool.false_eq_true] at h2'

/-- Sufficient gap checker along a residue class: if `coversGaps29 limit prev qs = true`, then
    the red quotient indices `qs` leave no gap of 29 consecutive uncovered indices in
    `[prev, limit)` (exact equivalence holds on sorted in-range inputs). -/
private def coversGaps29 (limit : ℕ) : ℕ → List ℕ → Bool
  | prev, [] => limit < prev + 29
  | prev, q :: qs => (q < prev + 29) && coversGaps29 limit (q + 1) qs

private theorem coversGaps29_sound {limit : ℕ} :
    ∀ (qs : List ℕ) (prev s : ℕ),
      coversGaps29 limit prev qs = true →
      prev ≤ s → s + 29 ≤ limit →
      ∃ q ∈ qs, s ≤ q ∧ q < s + 29
  | [], prev, s, h, hps, hlim => by
    simp only [coversGaps29, decide_eq_true_eq] at h
    omega
  | q :: rest, prev, s, h, hps, hlim => by
    simp only [coversGaps29, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hq, hrest⟩
    by_cases hsq : s ≤ q
    · exact ⟨q, List.mem_cons_self, hsq, by omega⟩
    · rcases coversGaps29_sound rest (q + 1) s hrest (by omega) hlim with ⟨q', hq', h1, h2⟩
      exact ⟨q', List.mem_cons_of_mem _ hq', h1, h2⟩

private def checkStepGaps (sortedReds : List ℕ) (n d : ℕ) : Bool :=
  (List.range d).all fun r =>
    let limit := if r < n then (n - 1 - r) / d + 1 else 0
    let qs := (sortedReds.filter fun x => x % d == r).map (· / d)
    coversGaps29 limit 0 qs

private def checkAllStepsGaps (sortedReds : List ℕ) (n dMax : ℕ) : Bool :=
  (List.range dMax).all fun d0 => checkStepGaps sortedReds n (d0 + 1)

private theorem noBlueAP29_of_gaps {n dMax : ℕ} {leftReds sortedReds : List ℕ}
    (hmax : ∀ d : ℕ, 28 * d < n → d ≤ dMax)
    (hsound : sortedReds.all (isRedBool n leftReds) = true)
    (hchk : checkAllStepsGaps sortedReds n dMax = true) :
    ¬ HasBlueAP29 (coloringFromLeftReds n leftReds) := by
  rintro ⟨a, d, hd, h28, hbl⟩
  have hd_le : d ≤ dMax := hmax d (by omega)
  have hstep : checkStepGaps sortedReds n d = true := by
    have hmem := List.all_eq_true.mp hchk (d - 1) (List.mem_range.mpr (by omega))
    have heq : d - 1 + 1 = d := by omega
    simpa [heq] using hmem
  set r := a % d
  set s := a / d
  have hr_lt_d : r < d := Nat.mod_lt a (by omega)
  have ha_eq : r + s * d = a := by
    have := Nat.mod_add_div a d
    simpa [r, s, Nat.mul_comm] using this
  have hr_lt_n : r < n := by omega
  have hgap : coversGaps29 ((n - 1 - r) / d + 1) 0
      ((sortedReds.filter fun x => x % d == r).map (· / d)) = true := by
    have hmem := List.all_eq_true.mp hstep r (List.mem_range.mpr hr_lt_d)
    simpa [hr_lt_n] using hmem
  have hs_le : s + 28 ≤ (n - 1 - r) / d := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
    have hmul : (s + 28) * d = s * d + 28 * d := Nat.add_mul s 28 d
    omega
  have hlim : s + 29 ≤ (n - 1 - r) / d + 1 := by omega
  rcases coversGaps29_sound _ 0 s hgap (Nat.zero_le s) hlim with ⟨q, hq_mem, hsq, hq_lt⟩
  rw [List.mem_map] at hq_mem
  rcases hq_mem with ⟨x, hx_filt, hxq⟩
  rw [List.mem_filter] at hx_filt
  rcases hx_filt with ⟨hx_in, hx_mod⟩
  have hx_r : x % d = r := eq_of_beq hx_mod
  have hx_eq : x = r + q * d := by
    have := Nat.mod_add_div x d
    rw [hx_r, hxq, Nat.mul_comm] at this
    exact this.symm
  set j := q - s
  have hj_lt : j < 29 := by omega
  have hpos_eq : a + j * d = x := by
    have hmul : (s + j) * d = s * d + j * d := Nat.add_mul s j d
    have hq_eq : s + j = q := by omega
    rw [← ha_eq, hx_eq, ← hq_eq, hmul]
    omega
  have hlt_j : a + j * d < n := by
    have : j * d ≤ 28 * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hred_x : isRedBool n leftReds x = true := List.all_eq_true.mp hsound x hx_in
  have hcol_red : coloringFromLeftReds n leftReds ⟨a + j * d, hlt_j⟩ = Color.red :=
    coloringFromLeftReds_eq_red_of_isRedBool (by simpa [hpos_eq] using hred_x)
  have hcol_blue := hbl j hj_lt hlt_j
  rw [hcol_red] at hcol_blue
  cases hcol_blue

/-! ### Fast symbolic `redCount` calculation for disjoint left-half lists -/

private theorem filter_length_eq_add {α : Type} (l : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ l, !(p x && q x) = true) :
    (l.filter fun x => p x || q x).length = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hd := hdisj a List.mem_cons_self
    have ih' := ih (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))
    cases hp : p a <;> cases hq : q a
    · simp [hp, hq, ih']
    · simp [hp, hq, ih']; omega
    · simp [hp, hq, ih']; omega
    · simp [hp, hq] at hd

private theorem filter_range_beq_length (m a : ℕ) (ha : a < m) :
    ((List.range m).filter fun x => x == a).length = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : a = m
    · subst h
      have hzero : ((List.range a).filter fun x => x == a).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx
        rw [List.mem_range] at hx
        simp only [beq_iff_eq]
        omega
      simp [hzero]
    · have hlt : a < m := by omega
      have hne : (m == a) = false := beq_false_of_ne (Ne.symm h)
      simp [ih hlt, hne]

private theorem filter_range_mem_length (m : ℕ) :
    ∀ L : List ℕ, L.Nodup → (∀ x ∈ L, x < m) →
      ((List.range m).filter fun x => decide (x ∈ L)).length = L.length
  | [], _, _ => by simp
  | a :: t, hnd, hlt => by
    have ha_notin : a ∉ t := (List.nodup_cons.mp hnd).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha_lt : a < m := hlt a List.mem_cons_self
    have ht_lt : ∀ x ∈ t, x < m := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have heq_f : ((List.range m).filter fun x => decide (x ∈ a :: t)) =
        (List.range m).filter fun x => (x == a) || decide (x ∈ t) := by
      congr 1; funext x
      by_cases hxa : x = a <;> by_cases hxt : x ∈ t <;> simp [hxa, hxt]
    rw [heq_f, filter_length_eq_add, filter_range_beq_length m a ha_lt,
      filter_range_mem_length m t ht_nd ht_lt]
    · simp; omega
    · intro x _
      by_cases hxa : x = a
      · subst hxa; simp [ha_notin]
      · simp [beq_false_of_ne hxa]

private theorem redCount_eq_allReds0_length {n : ℕ} {leftReds : List ℕ}
    (hnd : (allReds0 n leftReds).Nodup)
    (hbnd : ∀ k ∈ leftReds, 1 ≤ k ∧ k ≤ n) :
    redCount (coloringFromLeftReds n leftReds) = (allReds0 n leftReds).length := by
  have hlt : ∀ x ∈ allReds0 n leftReds, x < n := by
    intro x hx
    simp only [allReds0, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · have := hbnd k hk; omega
    · have := hbnd k hk; omega
  have hiff : ∀ i : Fin n,
      decide (coloringFromLeftReds n leftReds i = Color.red) =
        decide (i.val ∈ allReds0 n leftReds) := by
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · exact mem_allReds0_of_eq_red
    · intro hx
      simp only [allReds0, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩
      · have := hbnd k hk
        have h1 : i.val + 1 = k := by omega
        simp [coloringFromLeftReds, h1, hk]
      · have := hbnd k hk
        have h2 : n - i.val = k := by omega
        simp [coloringFromLeftReds, h2, hk]
  have hlen_fin :
      redCount (coloringFromLeftReds n leftReds) =
        ((List.finRange n).map Fin.val |>.filter fun x => decide (x ∈ allReds0 n leftReds)).length := by
    unfold redCount
    rw [List.filter_map, List.length_map]
    congr 2
    funext i
    exact hiff i
  have hmap_fin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) (fun i _ _ => by simp)
  rw [hlen_fin, hmap_fin]
  exact filter_range_mem_length n (allReds0 n leftReds) hnd hlt

/-! ### Kernel-checked verification for `witness809` -/

private def sortedReds809 : List ℕ := mkSortedReds 809 leftReds809
private def bst809 : NatBST := mkRedBST sortedReds809

private theorem bst809_cov : (allReds0 809 leftReds809).all bst809.mem = true := by decide
private theorem redAP3_809 : noRedAP3Check bst809 (allReds0 809 leftReds809) = true := by decide
private theorem sorted809_sound : sortedReds809.all (isRedBool 809 leftReds809) = true := by decide
private theorem blueAP29_809 : checkAllStepsGaps sortedReds809 809 28 = true := by decide

/-- The published length-809 coloring from Table 1 is admissible for `(3, 29)`. -/
theorem isAdmissible_witness809 : IsAdmissible 809 witness809 :=
  ⟨isPalindromic_coloringFromLeftReds 809 leftReds809,
   noRedAP3_of_check bst809 bst809_cov redAP3_809,
   noBlueAP29_of_gaps (fun _ h => by omega) sorted809_sound blueAP29_809⟩

/-! ### Kernel-checked verification for `witness820` -/

private def sortedReds820 : List ℕ := mkSortedReds 820 leftReds820
private def bst820 : NatBST := mkRedBST sortedReds820

private theorem bst820_cov : (allReds0 820 leftReds820).all bst820.mem = true := by decide
private theorem redAP3_820 : noRedAP3Check bst820 (allReds0 820 leftReds820) = true := by decide
private theorem sorted820_sound : sortedReds820.all (isRedBool 820 leftReds820) = true := by decide
private theorem blueAP29_820 : checkAllStepsGaps sortedReds820 820 29 = true := by decide

/-- The published length-820 coloring from Table 1 is admissible for `(3, 29)`. -/
theorem isAdmissible_witness820 : IsAdmissible 820 witness820 :=
  ⟨isPalindromic_coloringFromLeftReds 820 leftReds820,
   noRedAP3_of_check bst820 bst820_cov redAP3_820,
   noBlueAP29_of_gaps (fun _ h => by omega) sorted820_sound blueAP29_820⟩

/-! ### Derived length-810 witness (5 end deletions from `witness820`) and counts -/

private theorem leftReds810_eq_shift :
    leftReds810 = leftReds820.map (fun x => x - 5) := by decide

private theorem leftReds820_ge_14 :
    leftReds820.all (fun x => decide (14 ≤ x)) = true := by decide

/-- Every position of `witness810` matches `witness820` shifted inward by 5 from each end. -/
theorem witness810_eq_trim5 (i : Fin 810) :
    witness810 i = witness820 ⟨i.val + 5, by omega⟩ := by
  simp only [witness810, witness820, coloringFromLeftReds, leftReds810_eq_shift]
  have hmem1 : (i.val + 1) ∈ leftReds820.map (fun x => x - 5) ↔ (i.val + 5 + 1) ∈ leftReds820 := by
    constructor
    · intro h
      rcases List.mem_map.mp h with ⟨x, hx, hsub⟩
      have hx14 : 14 ≤ x := by
        simpa [decide_eq_true_eq] using List.all_eq_true.mp leftReds820_ge_14 x hx
      have : x = i.val + 5 + 1 := by omega
      rwa [← this]
    · intro h
      exact List.mem_map.mpr ⟨i.val + 5 + 1, h, by omega⟩
  have hmem2 : (810 - i.val) ∈ leftReds820.map (fun x => x - 5) ↔ (820 - (i.val + 5)) ∈ leftReds820 := by
    constructor
    · intro h
      rcases List.mem_map.mp h with ⟨x, hx, hsub⟩
      have hx14 : 14 ≤ x := by
        simpa [decide_eq_true_eq] using List.all_eq_true.mp leftReds820_ge_14 x hx
      have : x = 820 - (i.val + 5) := by omega
      rwa [← this]
    · intro h
      exact List.mem_map.mpr ⟨820 - (i.val + 5), h, by omega⟩
  simp only [hmem1, hmem2]

/-- The derived length-810 coloring from Table 1 is admissible for `(3, 29)`. -/
theorem isAdmissible_witness810 : IsAdmissible 810 witness810 := by
  have h5 : IsAdmissible (820 - 2 - 2 - 2 - 2 - 2)
      (trimColoring (trimColoring (trimColoring (trimColoring (trimColoring witness820))))) :=
    isAdmissible_trimColoring (by omega)
      (isAdmissible_trimColoring (by omega)
        (isAdmissible_trimColoring (by omega)
          (isAdmissible_trimColoring (by omega)
            (isAdmissible_trimColoring (by omega) isAdmissible_witness820))))
  have hfun : witness810 =
      trimColoring (trimColoring (trimColoring (trimColoring (trimColoring witness820)))) := by
    funext i
    rw [witness810_eq_trim5 i]
    rfl
  simpa [← hfun] using h5

private theorem nodup_allReds0_809 : (allReds0 809 leftReds809).Nodup := by decide
private theorem bnd_leftReds809 : ∀ k ∈ leftReds809, 1 ≤ k ∧ k ≤ 809 := by decide
private theorem nodup_allReds0_820 : (allReds0 820 leftReds820).Nodup := by decide
private theorem bnd_leftReds820 : ∀ k ∈ leftReds820, 1 ≤ k ∧ k ≤ 820 := by decide
private theorem nodup_allReds0_810 : (allReds0 810 leftReds810).Nodup := by decide
private theorem bnd_leftReds810 : ∀ k ∈ leftReds810, 1 ≤ k ∧ k ≤ 810 := by decide

theorem witness809_meta :
    leftReds809.length = 35 ∧ redCount witness809 = 70 ∧
      witness809 (404 : Fin 809) = Color.blue := by
  refine ⟨by decide, ?_, by decide⟩
  rw [witness809, redCount_eq_allReds0_length nodup_allReds0_809 bnd_leftReds809]
  decide

theorem witness820_meta :
    leftReds820.length = 38 ∧ redCount witness820 = 76 := by
  refine ⟨by decide, ?_⟩
  rw [witness820, redCount_eq_allReds0_length nodup_allReds0_820 bnd_leftReds820]
  decide

theorem witness810_meta :
    leftReds810.length = 38 ∧ redCount witness810 = 76 := by
  refine ⟨by decide, ?_⟩
  rw [witness810, redCount_eq_allReds0_length nodup_allReds0_810 bnd_leftReds810]
  decide

/-- Every odd length `1 ≤ n ≤ 809` admits an admissible palindromic `(3, 29)` coloring. -/
theorem hasAdmissible_odd_le_809 {n : ℕ} (h1 : 1 ≤ n) (hle : n ≤ 809) (hodd : Odd n) :
    HasAdmissible n := by
  rcases hodd with ⟨k, rfl⟩
  exact hasAdmissible_of_le_of_parity h1 hle (by omega) ⟨witness809, isAdmissible_witness809⟩

/-- Every even length `2 ≤ n ≤ 820` admits an admissible palindromic `(3, 29)` coloring. -/
theorem hasAdmissible_even_le_820 {n : ℕ} (h2 : 2 ≤ n) (hle : n ≤ 820) (heven : Even n) :
    HasAdmissible n := by
  rcases heven with ⟨k, rfl⟩
  exact hasAdmissible_of_le_of_parity (by omega) hle (by omega) ⟨witness820, isAdmissible_witness820⟩

/-- Every positive length `1 ≤ n ≤ 810` admits an admissible palindromic `(3, 29)` coloring. -/
theorem hasAdmissible_le_810 {n : ℕ} (h1 : 1 ≤ n) (hle : n ≤ 810) : HasAdmissible n := by
  rcases Nat.even_or_odd n with heven | hodd
  · rcases heven with ⟨k, rfl⟩
    have h2 : 2 ≤ k + k := by omega
    exact hasAdmissible_even_le_820 h2 (by omega) ⟨k, rfl⟩
  · have h809 : n ≤ 809 := by
      rcases hodd with ⟨k, rfl⟩
      omega
    exact hasAdmissible_odd_le_809 h1 h809 hodd

end PalindromicVDW
