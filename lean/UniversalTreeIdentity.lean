module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

/-!
# Universal Tree Identity, Forest Dichotomy, and Adjacent Second Difference

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.
License: MIT

Native Mathlib `SimpleGraph` formalization of:
1. **Lemma 6.1** (`lem:adj-d2`): deterministic adjacent second difference
   `D^2_{x,y} alpha(G) = -Delta_x alpha(G) * Delta_y alpha(G)` for any finite simple graph `G`
   and adjacent added vertices `x, y`.
2. **Theorem 1.4(e), eq. (42)** (`eq:n5-tree`): the Universal Tree Identity
   `F(T) := sum_{U subseteq V(T)} (-1)^{|V(T)| - |U|} alpha(T[U]) = (-1)^{|V(T)| - 1}`
   for every finite tree `T : SimpleGraph V` (`T.IsTree`), proved via exact Karp-Sipser
   leaf reduction and the alternating leaf-removal recurrence `F(T) = -F(T - v)`.
3. **Exact Forest Dichotomy**: for every finite nonempty forest `H` (`H.IsAcyclic`),
   `F(H) = (-1)^{|V(H)| - 1}` when `H` is connected (a tree), and `F(H) = 0` whenever
   `H` is disconnected (in particular whenever `H` has an isolated vertex and `|V(H)| >= 2`).
4. **Subset Indicator Cancellation**: the exact inclusion-exclusion identity used in the
   proof of Theorem 1.4(e) (`paper.tex`, Section 6.4).

**Scope boundary:** The asymptotic Poisson-chaos expansion, planting total-variation bound,
conditional tree-chaos lower bound (eq. (43)), and `L^infty` avalanche obstruction in
Theorem 1.4(e) remain paper-only and are NOT formalized here.
-/

@[expose] public section

namespace SparseIS.UniversalTreeIdentity

open Finset SimpleGraph
open scoped BigOperators Classical

section IndepNumOn

variable {V : Type*} [DecidableEq V]

/-- Independence number `alpha(G[U])` of the subgraph induced by a finite vertex subset `U`. -/
noncomputable def indepNumOn (G : SimpleGraph V) (U : Finset V) : ℕ :=
  (G.induce (U : Set V)).indepNum

theorem card_le_indepNumOn {G : SimpleGraph V} {U S : Finset V}
    (hSU : S ⊆ U) (hS : G.IsIndepSet (S : Set V)) :
    S.card ≤ indepNumOn G U := by
  let S' : Finset (U : Set V) := S.subtype (· ∈ U)
  have hcard : S'.card = S.card := by
    simp [S', Finset.card_subtype, Finset.filter_true_of_mem (fun x hx => hSU hx)]
  have hind : (G.induce (U : Set V)).IsIndepSet (S' : Set (U : Set V)) := by
    intro x hx y hy hxy
    have hxS : (x : V) ∈ S := by simpa [S'] using hx
    have hyS : (y : V) ∈ S := by simpa [S'] using hy
    have hne : (x : V) ≠ (y : V) := fun h => hxy (Subtype.ext h)
    exact hS hxS hyS hne
  simpa [indepNumOn, hcard] using hind.card_le_indepNum

omit [DecidableEq V] in
theorem exists_indepSet_card_eq_indepNumOn (G : SimpleGraph V) (U : Finset V) :
    ∃ S : Finset V, S ⊆ U ∧ G.IsIndepSet (S : Set V) ∧ S.card = indepNumOn G U := by
  obtain ⟨S', hS'⟩ := (G.induce (U : Set V)).exists_isNIndepSet_indepNum
  refine ⟨S'.map (Function.Embedding.subtype (· ∈ U)), ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
    exact y.2
  · intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
    have hne : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
    exact hS'.1 hx' hy' hne
  · simp [indepNumOn, hS'.2]

theorem indepNumOn_eq_indepNum_univ [Fintype V] (G : SimpleGraph V) :
    indepNumOn G Finset.univ = G.indepNum := by
  apply le_antisymm
  · obtain ⟨S, _, hS, hcard⟩ := exists_indepSet_card_eq_indepNumOn G Finset.univ
    rw [← hcard]
    exact hS.card_le_indepNum
  · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    rw [← hS.2]
    exact card_le_indepNumOn (Finset.subset_univ S) hS.1

omit [DecidableEq V] in
theorem indepNumOn_empty (G : SimpleGraph V) :
    indepNumOn G ∅ = 0 := by
  obtain ⟨S, hSU, _, hcard⟩ := exists_indepSet_card_eq_indepNumOn G ∅
  rw [Finset.subset_empty] at hSU
  rw [← hcard, hSU, Finset.card_empty]

theorem indepNumOn_singleton (G : SimpleGraph V) (v : V) :
    indepNumOn G {v} = 1 := by
  apply le_antisymm
  · obtain ⟨S, hSU, _, hcard⟩ := exists_indepSet_card_eq_indepNumOn G {v}
    rw [← hcard]
    exact (Finset.card_le_card hSU).trans (by simp)
  · have hind : G.IsIndepSet (({v} : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    simpa using card_le_indepNumOn (Finset.Subset.refl {v}) hind

theorem indepNumOn_mono (G : SimpleGraph V) {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    indepNumOn G U₁ ≤ indepNumOn G U₂ := by
  obtain ⟨S, hSU₁, hS, hcard⟩ := exists_indepSet_card_eq_indepNumOn G U₁
  rw [← hcard]
  exact card_le_indepNumOn (hSU₁.trans h) hS

theorem indepNumOn_insert_le (G : SimpleGraph V) (U : Finset V) (v : V) :
    indepNumOn G (insert v U) ≤ indepNumOn G U + 1 := by
  obtain ⟨S, hSU, hS, hcard⟩ := exists_indepSet_card_eq_indepNumOn G (insert v U)
  have hsub : S.erase v ⊆ U := by
    intro x hx
    have hx' := Finset.mem_erase.mp hx
    have hxins := hSU hx'.2
    rcases Finset.mem_insert.mp hxins with rfl | hxU
    · exact absurd rfl hx'.1
    · exact hxU
  have hind : G.IsIndepSet ((S.erase v : Finset V) : Set V) := by
    intro x hx y hy hxy
    exact hS (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
  have hle := card_le_indepNumOn hsub hind
  by_cases hv : v ∈ S
  · have hS_card : S.card = (S.erase v).card + 1 := (Finset.card_erase_add_one hv).symm
    omega
  · have hS_eq : S.erase v = S := Finset.erase_eq_of_notMem hv
    rw [hS_eq] at hle
    omega

/-- Adding an isolated vertex `v ∉ U` increases `alpha(G[U])` by exactly `1`. -/
theorem indepNumOn_insert_isolated (G : SimpleGraph V) {U : Finset V} {v : V}
    (hv : v ∉ U) (hiso : ∀ w ∈ U, ¬ G.Adj v w) :
    indepNumOn G (insert v U) = indepNumOn G U + 1 := by
  apply le_antisymm (indepNumOn_insert_le G U v)
  obtain ⟨S, hSU, hS, hcard⟩ := exists_indepSet_card_eq_indepNumOn G U
  have hvS : v ∉ S := fun h => hv (hSU h)
  have hind : G.IsIndepSet ((insert v S : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
    · exact absurd rfl hxy
    · exact hiso y (hSU hyS)
    · exact fun hadj => hiso x (hSU hxS) hadj.symm
    · exact hS hxS hyS hxy
  have hle := card_le_indepNumOn (Finset.insert_subset_insert v hSU) hind
  rw [Finset.card_insert_of_notMem hvS, hcard] at hle
  exact hle

/-- Karp-Sipser leaf reduction: if `v ∉ U` is adjacent only to `u ∈ U`, then
`alpha(G[U ∪ {v}]) = alpha(G[U \ {u}]) + 1`. -/
theorem indepNumOn_karp_sipser_leaf (G : SimpleGraph V) {U : Finset V} {u v : V}
    (hv : v ∉ U) (hu : u ∈ U) (hvu : G.Adj v u) (huniq : ∀ w ∈ U, G.Adj v w → w = u) :
    indepNumOn G (insert v U) = indepNumOn G (U.erase u) + 1 := by
  apply le_antisymm
  · obtain ⟨S, hSU, hS, hcard⟩ := exists_indepSet_card_eq_indepNumOn G (insert v U)
    by_cases huS : u ∈ S
    · have hvS : v ∉ S := fun hvS => hS hvS huS (fun h => hv (h ▸ hu)) hvu
      have hsub : S.erase u ⊆ U.erase u := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxu, hxS⟩
        rcases Finset.mem_insert.mp (hSU hxS) with rfl | hxU
        · exact absurd hxS hvS
        · exact Finset.mem_erase.mpr ⟨hxu, hxU⟩
      have hind : G.IsIndepSet ((S.erase u : Finset V) : Set V) := by
        intro x hx y hy hxy
        exact hS (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
      have hle := card_le_indepNumOn hsub hind
      have hS_card : S.card = (S.erase u).card + 1 := (Finset.card_erase_add_one huS).symm
      omega
    · have hsub : S.erase v ⊆ U.erase u := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxv, hxS⟩
        rcases Finset.mem_insert.mp (hSU hxS) with rfl | hxU
        · exact absurd rfl hxv
        · exact Finset.mem_erase.mpr ⟨fun hxu => huS (hxu ▸ hxS), hxU⟩
      have hind : G.IsIndepSet ((S.erase v : Finset V) : Set V) := by
        intro x hx y hy hxy
        exact hS (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
      have hle := card_le_indepNumOn hsub hind
      by_cases hvS : v ∈ S
      · have hS_card : S.card = (S.erase v).card + 1 := (Finset.card_erase_add_one hvS).symm
        omega
      · rw [Finset.erase_eq_of_notMem hvS] at hle
        omega
  · obtain ⟨S, hSU, hS, hcard⟩ := exists_indepSet_card_eq_indepNumOn G (U.erase u)
    have hvS : v ∉ S := fun hvS => hv (Finset.mem_of_mem_erase (hSU hvS))
    have hind : G.IsIndepSet ((insert v S : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · exact absurd rfl hxy
      · intro hadj
        have hyU := Finset.mem_erase.mp (hSU hyS)
        exact hyU.1 (huniq y hyU.2 hadj)
      · intro hadj
        have hxU := Finset.mem_erase.mp (hSU hxS)
        exact hxU.1 (huniq x hxU.2 hadj.symm)
      · exact hS hxS hyS hxy
    have hsub : insert v S ⊆ insert v U :=
      Finset.insert_subset_insert v (hSU.trans (Finset.erase_subset u U))
    have hle := card_le_indepNumOn hsub hind
    rw [Finset.card_insert_of_notMem hvS, hcard] at hle
    exact hle

/-- **Lemma 6.1 (Part 1)** (`lem:adj-d2`): if `x` and `y` are adjacent, then
`alpha(G[U ∪ {x, y}]) = max(alpha(G[U ∪ {x}]), alpha(G[U ∪ {y}]))`. -/
theorem indepNumOn_insert_adj_pair (G : SimpleGraph V) (U : Finset V) {x y : V}
    (hxy : G.Adj x y) :
    indepNumOn G (insert x (insert y U)) =
      max (indepNumOn G (insert x U)) (indepNumOn G (insert y U)) := by
  apply le_antisymm
  · obtain ⟨S, hSU, hS, hcard⟩ :=
      exists_indepSet_card_eq_indepNumOn G (insert x (insert y U))
    rw [← hcard]
    by_cases hxS : x ∈ S
    · have hyS : y ∉ S := fun hyS => hS hxS hyS hxy.ne hxy
      have hsub : S ⊆ insert x U := by
        intro z hz
        rcases Finset.mem_insert.mp (hSU hz) with rfl | hz'
        · exact Finset.mem_insert_self z U
        · rcases Finset.mem_insert.mp hz' with rfl | hzU
          · exact absurd hz hyS
          · exact Finset.mem_insert_of_mem hzU
      exact le_trans (card_le_indepNumOn hsub hS) (le_max_left _ _)
    · have hsub : S ⊆ insert y U := by
        intro z hz
        rcases Finset.mem_insert.mp (hSU hz) with rfl | hz'
        · exact absurd hz hxS
        · exact hz'
      exact le_trans (card_le_indepNumOn hsub hS) (le_max_right _ _)
  · apply max_le
    · apply indepNumOn_mono G
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzU
      · exact Finset.mem_insert_self z _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzU)
    · apply indepNumOn_mono G
      intro z hz
      exact Finset.mem_insert_of_mem hz

/-- **Lemma 6.1 (Part 2)** (`lem:adj-d2`): exact deterministic adjacent second-difference identity
`D^2_{x,y} alpha(G[U]) = -Delta_x alpha(G[U]) * Delta_y alpha(G[U])`. -/
theorem adjacent_second_difference_exact (G : SimpleGraph V) (U : Finset V) {x y : V}
    (hxy : G.Adj x y) :
    (indepNumOn G (insert x (insert y U)) : ℤ) - (indepNumOn G (insert x U) : ℤ) -
      (indepNumOn G (insert y U) : ℤ) + (indepNumOn G U : ℤ) =
      -(((indepNumOn G (insert x U) : ℤ) - (indepNumOn G U : ℤ)) *
        ((indepNumOn G (insert y U) : ℤ) - (indepNumOn G U : ℤ))) := by
  rw [indepNumOn_insert_adj_pair G U hxy]
  have hx0 : indepNumOn G U ≤ indepNumOn G (insert x U) :=
    indepNumOn_mono G (Finset.subset_insert x U)
  have hx1 : indepNumOn G (insert x U) ≤ indepNumOn G U + 1 := indepNumOn_insert_le G U x
  have hy0 : indepNumOn G U ≤ indepNumOn G (insert y U) :=
    indepNumOn_mono G (Finset.subset_insert y U)
  have hy1 : indepNumOn G (insert y U) ≤ indepNumOn G U + 1 := indepNumOn_insert_le G U y
  have hdx : indepNumOn G (insert x U) = indepNumOn G U ∨
      indepNumOn G (insert x U) = indepNumOn G U + 1 := by omega
  have hdy : indepNumOn G (insert y U) = indepNumOn G U ∨
      indepNumOn G (insert y U) = indepNumOn G U + 1 := by omega
  rcases hdx with hx | hx <;> rcases hdy with hy | hy <;>
    simp [hx, hy]

/-- Additivity of `indepNumOn` across two vertex subsets with no edges between them. -/
theorem indepNumOn_union_of_no_cross_edges (G : SimpleGraph V) {A B : Finset V}
    (hdisj : Disjoint A B) (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    indepNumOn G (A ∪ B) = indepNumOn G A + indepNumOn G B := by
  apply le_antisymm
  · obtain ⟨S, hSAB, hS, hcard⟩ := exists_indepSet_card_eq_indepNumOn G (A ∪ B)
    have hSA : S ∩ A ⊆ A := Finset.inter_subset_right
    have hSB : S ∩ B ⊆ B := Finset.inter_subset_right
    have hindA : G.IsIndepSet ((S ∩ A : Finset V) : Set V) := by
      intro x hx y hy hxy
      exact hS (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hxy
    have hindB : G.IsIndepSet ((S ∩ B : Finset V) : Set V) := by
      intro x hx y hy hxy
      exact hS (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hxy
    have hsplit : S = (S ∩ A) ∪ (S ∩ B) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hx
        rcases Finset.mem_union.mp (hSAB hx) with hxA | hxB
        · exact Or.inl ⟨hx, hxA⟩
        · exact Or.inr ⟨hx, hxB⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisjAB : Disjoint (S ∩ A) (S ∩ B) :=
      Finset.disjoint_left.mpr fun x hxA hxB =>
        Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hxA).2 (Finset.mem_inter.mp hxB).2
    rw [← hcard, hsplit, Finset.card_union_of_disjoint hdisjAB]
    exact Nat.add_le_add (card_le_indepNumOn hSA hindA) (card_le_indepNumOn hSB hindB)
  · obtain ⟨SA, hSAA, hindA, hcardA⟩ := exists_indepSet_card_eq_indepNumOn G A
    obtain ⟨SB, hSBB, hindB, hcardB⟩ := exists_indepSet_card_eq_indepNumOn G B
    have hdisjS : Disjoint SA SB :=
      Finset.disjoint_left.mpr fun x hxA hxB =>
        Finset.disjoint_left.mp hdisj (hSAA hxA) (hSBB hxB)
    have hind : G.IsIndepSet ((SA ∪ SB : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
      rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
      · exact hindA hxA hyA hxy
      · exact hno x (hSAA hxA) y (hSBB hyB)
      · exact fun hadj => hno y (hSAA hyA) x (hSBB hxB) hadj.symm
      · exact hindB hxB hyB hxy
    have hle := card_le_indepNumOn (Finset.union_subset_union hSAA hSBB) hind
    rw [Finset.card_union_of_disjoint hdisjS, hcardA, hcardB] at hle
    exact hle

end IndepNumOn

section AlternatingSum

variable {V : Type*} [DecidableEq V]

/-- Alternating inclusion-exclusion sum `F(G[S]) := sum_{U ⊆ S} (-1)^{|S|-|U|} alpha(G[U])`. -/
noncomputable def altIndepSumOn (G : SimpleGraph V) (S : Finset V) : ℤ :=
  ∑ U ∈ S.powerset, (-1 : ℤ) ^ (S.card - U.card) * (indepNumOn G U : ℤ)

/-- Global alternating inclusion-exclusion sum `F(G)` from Theorem 1.4(e), eq. (42). -/
noncomputable def altIndepSum [Fintype V] (G : SimpleGraph V) : ℤ :=
  ∑ U : Finset V, (-1 : ℤ) ^ (Fintype.card V - U.card) * (indepNumOn G U : ℤ)

omit [DecidableEq V] in
theorem altIndepSum_eq_altIndepSumOn_univ [Fintype V] (G : SimpleGraph V) :
    altIndepSum G = altIndepSumOn G Finset.univ := by
  simp [altIndepSum, altIndepSumOn, Finset.powerset_univ]

/-- Pairing subsets `W ⊆ S \ {v}` with `insert v W` over `S.powerset`. -/
theorem sum_powerset_split {S : Finset V} {v : V} (hv : v ∈ S) (f : Finset V → ℤ) :
    ∑ U ∈ S.powerset, f U =
      ∑ W ∈ (S.erase v).powerset, (f W + f (insert v W)) := by
  have hS : insert v (S.erase v) = S := Finset.insert_erase hv
  have hv_not : v ∉ S.erase v := Finset.notMem_erase v S
  have hdisj : Disjoint (S.erase v).powerset ((S.erase v).powerset.image (insert v)) := by
    rw [Finset.disjoint_left]
    intro A hA hAimg
    rcases Finset.mem_image.mp hAimg with ⟨B, _, rfl⟩
    have hsub := Finset.mem_powerset.mp hA
    exact hv_not (hsub (Finset.mem_insert_self v B))
  have hpow : S.powerset =
      (S.erase v).powerset ∪ (S.erase v).powerset.image (insert v) := by
    conv_lhs => rw [← hS]
    exact Finset.powerset_insert (S.erase v) v
  rw [hpow, Finset.sum_union hdisj, Finset.sum_image]
  · rw [Finset.sum_add_distrib]
  · intro A hA B hB hab
    have hvA : v ∉ A := fun h => hv_not (Finset.mem_powerset.mp hA h)
    have hvB : v ∉ B := fun h => hv_not (Finset.mem_powerset.mp hB h)
    have h1 : (insert v A).erase v = A := Finset.erase_insert hvA
    have h2 : (insert v B).erase v = B := Finset.erase_insert hvB
    rw [← h1, ← h2, hab]

/-- Alternating binomial sum over the powerset of any nonempty finset vanishes. -/
theorem sum_powerset_alt_eq_zero {S : Finset V} (hS : S.Nonempty) :
    ∑ U ∈ S.powerset, (-1 : ℤ) ^ (S.card - U.card) = 0 := by
  rcases hS with ⟨v, hv⟩
  rw [sum_powerset_split hv]
  refine Finset.sum_eq_zero fun W hW => ?_
  have hsub : W ⊆ S.erase v := Finset.mem_powerset.mp hW
  have hvW : v ∉ W := fun h => Finset.notMem_erase v S (hsub h)
  have hcardW : W.card ≤ (S.erase v).card := Finset.card_le_card hsub
  have hcardS : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hv
  have hsub_eq : S.card - W.card = (S.card - (W.card + 1)) + 1 := by omega
  rw [Finset.card_insert_of_notMem hvW, hsub_eq, pow_succ]
  ring

/-- Isolated vertex vanishing: if `v ∈ S` is isolated in `G[S]` and `|S| >= 2`, then `F(G[S]) = 0`. -/
theorem altIndepSumOn_isolated_eq_zero (G : SimpleGraph V) {S : Finset V} {v : V}
    (hv : v ∈ S) (hcard : 2 ≤ S.card) (hiso : ∀ w ∈ S, ¬ G.Adj v w) :
    altIndepSumOn G S = 0 := by
  unfold altIndepSumOn
  rw [sum_powerset_split hv]
  have hS'card : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hv
  have hS'ne : (S.erase v).Nonempty := Finset.card_pos.mp (by omega)
  have hstep :
      ∑ W ∈ (S.erase v).powerset,
          ((-1 : ℤ) ^ (S.card - W.card) * (indepNumOn G W : ℤ) +
           (-1 : ℤ) ^ (S.card - (insert v W).card) * (indepNumOn G (insert v W) : ℤ)) =
      ∑ W ∈ (S.erase v).powerset, (-1 : ℤ) ^ ((S.erase v).card - W.card) := by
    refine Finset.sum_congr rfl fun W hW => ?_
    have hsub : W ⊆ S.erase v := Finset.mem_powerset.mp hW
    have hvW : v ∉ W := fun h => Finset.notMem_erase v S (hsub h)
    have hWle : W.card ≤ (S.erase v).card := Finset.card_le_card hsub
    have hisoW : ∀ w ∈ W, ¬ G.Adj v w := fun w hw =>
      hiso w (Finset.mem_of_mem_erase (hsub hw))
    rw [indepNumOn_insert_isolated G hvW hisoW, Finset.card_insert_of_notMem hvW]
    have h1 : S.card - W.card = ((S.erase v).card - W.card) + 1 := by omega
    have h2 : S.card - (W.card + 1) = (S.erase v).card - W.card := by omega
    rw [h1, h2, pow_succ]
    push_cast
    ring
  rw [hstep, sum_powerset_alt_eq_zero hS'ne]

/-- Exact leaf-removal recurrence: if `v ∈ S` has unique neighbor `u ∈ S` and `|S| >= 3`,
then `F(G[S]) = -F(G[S \ {v}])`. -/
theorem altIndepSumOn_leaf_recurrence (G : SimpleGraph V) {S : Finset V} {u v : V}
    (hv : v ∈ S) (hu : u ∈ S) (huv : u ≠ v) (hcard : 3 ≤ S.card)
    (hvu : G.Adj v u) (huniq : ∀ w ∈ S, G.Adj v w → w = u) :
    altIndepSumOn G S = -altIndepSumOn G (S.erase v) := by
  set S' := S.erase v with hS'_def
  have hu' : u ∈ S' := Finset.mem_erase.mpr ⟨huv, hu⟩
  set S'' := S'.erase u with hS''_def
  have hS'card : S'.card + 1 = S.card := Finset.card_erase_add_one hv
  have hS''card : S''.card + 1 = S'.card := Finset.card_erase_add_one hu'
  have hS''ne : S''.Nonempty := Finset.card_pos.mp (by omega)
  have hLHS :
      altIndepSumOn G S =
        ∑ W ∈ S'.powerset,
          (-1 : ℤ) ^ (S'.card - W.card) *
            ((indepNumOn G (insert v W) : ℤ) - (indepNumOn G W : ℤ)) := by
    unfold altIndepSumOn
    rw [sum_powerset_split hv]
    refine Finset.sum_congr rfl fun W hW => ?_
    have hsub : W ⊆ S' := Finset.mem_powerset.mp hW
    have hvW : v ∉ W := fun h => Finset.notMem_erase v S (hsub h)
    have hWle : W.card ≤ S'.card := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hvW]
    have h1 : S.card - W.card = (S'.card - W.card) + 1 := by omega
    have h2 : S.card - (W.card + 1) = S'.card - W.card := by omega
    rw [h1, h2, pow_succ]
    ring
  rw [hLHS, sum_powerset_split hu']
  have hRHS :
      altIndepSumOn G S' =
        ∑ W ∈ S''.powerset,
          (-1 : ℤ) ^ (S''.card - W.card) *
            ((indepNumOn G (insert u W) : ℤ) - (indepNumOn G W : ℤ)) := by
    unfold altIndepSumOn
    rw [sum_powerset_split hu']
    refine Finset.sum_congr rfl fun W hW => ?_
    have hsub : W ⊆ S'' := Finset.mem_powerset.mp hW
    have huW : u ∉ W := fun h => Finset.notMem_erase u S' (hsub h)
    have hWle : W.card ≤ S''.card := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem huW]
    have h1 : S'.card - W.card = (S''.card - W.card) + 1 := by omega
    have h2 : S'.card - (W.card + 1) = S''.card - W.card := by omega
    rw [h1, h2, pow_succ]
    ring
  rw [hRHS, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun W hW => ?_
  have hsub : W ⊆ S'' := Finset.mem_powerset.mp hW
  have huW : u ∉ W := fun h => Finset.notMem_erase u S' (hsub h)
  have hvW : v ∉ W := fun h => Finset.notMem_erase v S (Finset.mem_of_mem_erase (hsub h))
  have hv_ins : v ∉ insert u W := by
    intro h
    rcases Finset.mem_insert.mp h with hvu_eq | hvW'
    · exact huv hvu_eq.symm
    · exact hvW hvW'
  have hisoW : ∀ w ∈ W, ¬ G.Adj v w := fun w hw hadj => by
    have hw' := Finset.mem_erase.mp (hsub hw)
    exact hw'.1 (huniq w (Finset.mem_of_mem_erase hw'.2) hadj)
  have huniq_ins : ∀ w ∈ insert u W, G.Adj v w → w = u := fun w hw hadj => by
    rcases Finset.mem_insert.mp hw with rfl | hwW
    · rfl
    · exact absurd hadj (hisoW w hwW)
  have hks := indepNumOn_karp_sipser_leaf G hv_ins (Finset.mem_insert_self u W) hvu huniq_ins
  rw [Finset.erase_insert huW] at hks
  have hiso := indepNumOn_insert_isolated G hvW hisoW
  have hWle : W.card ≤ S''.card := Finset.card_le_card hsub
  have h1 : S'.card - W.card = (S''.card - W.card) + 1 := by omega
  have h2 : S'.card - (W.card + 1) = S''.card - W.card := by omega
  rw [hiso, hks, Finset.card_insert_of_notMem huW, h1, h2, pow_succ]
  push_cast
  ring

/-- Vanishing of `F(G[A ∪ B])` whenever `A` and `B` are nonempty disjoint subsets with no
edges between them. -/
theorem altIndepSumOn_disjoint_union_eq_zero (G : SimpleGraph V) {A B : Finset V}
    (hdisj : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    altIndepSumOn G (A ∪ B) = 0 := by
  unfold altIndepSumOn
  have hbij :
      ∑ U ∈ (A ∪ B).powerset,
          (-1 : ℤ) ^ ((A ∪ B).card - U.card) * (indepNumOn G U : ℤ) =
      ∑ p ∈ A.powerset ×ˢ B.powerset,
          (-1 : ℤ) ^ ((A ∪ B).card - (p.1 ∪ p.2).card) * (indepNumOn G (p.1 ∪ p.2) : ℤ) := by
    symm
    refine Finset.sum_nbij (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      exact Finset.mem_powerset.mpr
        (Finset.union_subset_union (Finset.mem_powerset.mp hp1) (Finset.mem_powerset.mp hp2))
    · intro p hp q hq hpq
      dsimp only at hpq
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      have hp1A := Finset.mem_powerset.mp hp1
      have hp2B := Finset.mem_powerset.mp hp2
      have hq1A := Finset.mem_powerset.mp hq1
      have hq2B := Finset.mem_powerset.mp hq2
      ext x
      · constructor
        · intro hx
          have hx' : x ∈ q.1 ∪ q.2 := hpq ▸ Finset.mem_union_left p.2 hx
          rcases Finset.mem_union.mp hx' with h | h
          · exact h
          · exact absurd (hq2B h) (Finset.disjoint_left.mp hdisj (hp1A hx))
        · intro hx
          have hx' : x ∈ p.1 ∪ p.2 := hpq.symm ▸ Finset.mem_union_left q.2 hx
          rcases Finset.mem_union.mp hx' with h | h
          · exact h
          · exact absurd (hp2B h) (Finset.disjoint_left.mp hdisj (hq1A hx))
      · constructor
        · intro hx
          have hx' : x ∈ q.1 ∪ q.2 := hpq ▸ Finset.mem_union_right p.1 hx
          rcases Finset.mem_union.mp hx' with h | h
          · exact absurd (hp2B hx) (Finset.disjoint_left.mp hdisj (hq1A h))
          · exact h
        · intro hx
          have hx' : x ∈ p.1 ∪ p.2 := hpq.symm ▸ Finset.mem_union_right q.1 hx
          rcases Finset.mem_union.mp hx' with h | h
          · exact absurd (hq2B hx) (Finset.disjoint_left.mp hdisj (hp1A h))
          · exact h
    · intro U hU
      have hUAB := Finset.mem_powerset.mp hU
      refine ⟨(U ∩ A, U ∩ B), Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
         Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases Finset.mem_union.mp (hUAB hx) with hxA | hxB
        · exact Or.inl ⟨hx, hxA⟩
        · exact Or.inr ⟨hx, hxB⟩
    · intro p _; rfl
  rw [hbij, Finset.sum_product]
  have hterm :
      ∑ U₁ ∈ A.powerset, ∑ U₂ ∈ B.powerset,
          (-1 : ℤ) ^ ((A ∪ B).card - (U₁ ∪ U₂).card) * (indepNumOn G (U₁ ∪ U₂) : ℤ) =
      (∑ U₁ ∈ A.powerset, (-1 : ℤ) ^ (A.card - U₁.card) * (indepNumOn G U₁ : ℤ)) *
        (∑ U₂ ∈ B.powerset, (-1 : ℤ) ^ (B.card - U₂.card)) +
      (∑ U₁ ∈ A.powerset, (-1 : ℤ) ^ (A.card - U₁.card)) *
        (∑ U₂ ∈ B.powerset, (-1 : ℤ) ^ (B.card - U₂.card) * (indepNumOn G U₂ : ℤ)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U₁ hU₁ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U₂ hU₂ => ?_
    have hU₁A := Finset.mem_powerset.mp hU₁
    have hU₂B := Finset.mem_powerset.mp hU₂
    have hdisjU : Disjoint U₁ U₂ :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
        Finset.disjoint_left.mp hdisj (hU₁A hx₁) (hU₂B hx₂)
    have hnoU : ∀ a ∈ U₁, ∀ b ∈ U₂, ¬ G.Adj a b := fun a ha b hb => hno a (hU₁A ha) b (hU₂B hb)
    have hle1 : U₁.card ≤ A.card := Finset.card_le_card hU₁A
    have hle2 : U₂.card ≤ B.card := Finset.card_le_card hU₂B
    have hcard_eq : (A ∪ B).card - (U₁ ∪ U₂).card = (A.card - U₁.card) + (B.card - U₂.card) := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hdisjU]
      omega
    rw [indepNumOn_union_of_no_cross_edges G hdisjU hnoU, hcard_eq, pow_add]
    push_cast
    ring
  rw [hterm, sum_powerset_alt_eq_zero hB, sum_powerset_alt_eq_zero hA]
  ring

/-- Inclusion-exclusion indicator cancellation used in Theorem 1.4(e) (`paper.tex`, Section 6.4):
for `S₁ ⊆ U`, `sum_{U' ⊆ U} (-1)^{|U|-|U'|} alpha(G[U' ∩ S₁]) = 1_{S₁ = U} * F(G[U])`. -/
theorem altIndepSumOn_subset_indicator_cancel (G : SimpleGraph V) {U S₁ : Finset V}
    (hS₁ : S₁ ⊆ U) :
    ∑ U' ∈ U.powerset, (-1 : ℤ) ^ (U.card - U'.card) * (indepNumOn G (U' ∩ S₁) : ℤ) =
      if S₁ = U then altIndepSumOn G U else 0 := by
  split_ifs with hEq
  · subst hEq
    unfold altIndepSumOn
    refine Finset.sum_congr rfl fun U' hU' => ?_
    rw [Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hU')]
  · have hne : (U \ S₁).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hUS₁
      exact hEq (Finset.Subset.antisymm hS₁ hUS₁)
    rcases hne with ⟨x, hx⟩
    have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
    have hxS₁ : x ∉ S₁ := (Finset.mem_sdiff.mp hx).2
    rw [sum_powerset_split hxU]
    refine Finset.sum_eq_zero fun W hW => ?_
    have hsub : W ⊆ U.erase x := Finset.mem_powerset.mp hW
    have hxW : x ∉ W := fun h => Finset.notMem_erase x U (hsub h)
    have hWle : W.card ≤ (U.erase x).card := Finset.card_le_card hsub
    have hUcard : (U.erase x).card + 1 = U.card := Finset.card_erase_add_one hxU
    have hinter : insert x W ∩ S₁ = W ∩ S₁ := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hyW, hyS₁⟩
        · exact absurd hyS₁ hxS₁
        · exact ⟨hyW, hyS₁⟩
      · rintro ⟨hyW, hyS₁⟩
        exact ⟨Or.inr hyW, hyS₁⟩
    have hsub_eq : U.card - W.card = (U.card - (W.card + 1)) + 1 := by omega
    rw [hinter, Finset.card_insert_of_notMem hxW, hsub_eq, pow_succ]
    ring

/-- Auxiliary induction proving `altIndepSumOn G S = (-1)^{|S|-1}` whenever `G.induce S` is a tree. -/
theorem altIndepSumOn_of_isTree (G : SimpleGraph V) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n → (G.induce (S : Set V)).IsTree →
      altIndepSumOn G S = (-1 : ℤ) ^ (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hScard hTree
    have hSne : S.Nonempty := by
      obtain ⟨⟨v, hv⟩⟩ := hTree.connected.nonempty
      exact ⟨v, hv⟩
    have hn_pos : 1 ≤ n := by
      rw [← hScard]
      exact Finset.card_pos.mpr hSne
    by_cases hn1 : n = 1
    · subst hn1
      rcases Finset.card_eq_one.mp hScard with ⟨v, rfl⟩
      unfold altIndepSumOn
      have hpow : ({v} : Finset V).powerset = {∅, {v}} := by
        ext W
        simp [Finset.subset_singleton_iff]
      rw [hpow, Finset.sum_pair (by simp),
        Finset.card_empty, Finset.card_singleton, indepNumOn_empty, indepNumOn_singleton]
      norm_num
    · by_cases hn2 : n = 2
      · subst hn2
        rcases Finset.card_eq_two.mp hScard with ⟨u, v, huv, rfl⟩
        have huS : u ∈ ({u, v} : Finset V) := by simp
        have hvS : v ∈ ({u, v} : Finset V) := by simp
        have hreach : (G.induce (({u, v} : Finset V) : Set V)).Reachable ⟨u, huS⟩ ⟨v, hvS⟩ :=
          hTree.connected ⟨u, huS⟩ ⟨v, hvS⟩
        obtain ⟨p⟩ := hreach
        have hadj : G.Adj u v := by
          cases p with
          | nil => exact absurd rfl huv
          | cons hstep p' =>
            rename_i w
            have hw : w.1 = u ∨ w.1 = v := by simpa using w.2
            rcases hw with hwu | hwv
            · exact absurd (Subtype.ext hwu.symm) hstep.ne
            · exact hwv ▸ hstep
        have hind_uv : indepNumOn G {u, v} = 1 := by
          have h1 := indepNumOn_insert_adj_pair G ∅ hadj
          simpa [indepNumOn_singleton] using h1
        have hpow : ({u, v} : Finset V).powerset = {∅, {u}, {v}, {u, v}} := by
          ext W
          simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hW
            by_cases huW : u ∈ W <;> by_cases hvW : v ∈ W
            · right; right; right
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun hx => by simpa using hW hx, fun hx => by rcases hx with rfl | rfl <;> assumption⟩
            · right; left
              ext x; simp only [Finset.mem_singleton]
              refine ⟨fun hx => ?_, fun hx => hx ▸ huW⟩
              rcases Finset.mem_insert.mp (hW hx) with rfl | hx'
              · rfl
              · exact absurd (Finset.mem_singleton.mp hx' ▸ hx) hvW
            · right; right; left
              ext x; simp only [Finset.mem_singleton]
              refine ⟨fun hx => ?_, fun hx => hx ▸ hvW⟩
              rcases Finset.mem_insert.mp (hW hx) with rfl | hx'
              · exact absurd hx huW
              · exact Finset.mem_singleton.mp hx'
            · left
              ext x; simp only [Finset.notMem_empty, iff_false]
              intro hx
              rcases Finset.mem_insert.mp (hW hx) with rfl | hx'
              · exact huW hx
              · exact hvW (Finset.mem_singleton.mp hx' ▸ hx)
          · rintro (rfl | rfl | rfl | rfl)
            · exact Finset.empty_subset _
            · intro x hx; simp [Finset.mem_singleton.mp hx]
            · intro x hx; simp [Finset.mem_singleton.mp hx]
            · exact Finset.Subset.refl _
        unfold altIndepSumOn
        rw [hpow]
        have h01 : (∅ : Finset V) ≠ {u} := by simp
        have h02 : (∅ : Finset V) ≠ {v} := by simp
        have h03 : (∅ : Finset V) ≠ {u, v} := by simp
        have h12 : ({u} : Finset V) ≠ {v} := by
          intro h; exact huv (Finset.singleton_injective h)
        have h13 : ({u} : Finset V) ≠ {u, v} := by
          intro h
          have : v ∈ ({u} : Finset V) := h ▸ by simp
          exact huv (Finset.mem_singleton.mp this).symm
        have h23 : ({v} : Finset V) ≠ {u, v} := by
          intro h
          have : u ∈ ({v} : Finset V) := h ▸ by simp
          exact huv (Finset.mem_singleton.mp this)
        rw [Finset.sum_insert (by simp [h01, h02, h03]),
            Finset.sum_insert (by simp [h12, h13]),
            Finset.sum_insert (by simp [h23]),
            Finset.sum_singleton]
        rw [Finset.card_pair huv, Finset.card_empty, Finset.card_singleton, Finset.card_singleton,
            indepNumOn_empty, indepNumOn_singleton, indepNumOn_singleton, hind_uv]
        norm_num
      · have hn3 : 3 ≤ n := by omega
        have hNontriv : Nontrivial (S : Set V) := by
          rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨x, hx, y, hy, hxy⟩
          exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h)⟩⟩
        obtain ⟨v', hv'_deg⟩ := hTree.exists_vert_degree_one_of_nontrivial
        obtain ⟨u', hvu', huniq'⟩ :=
          (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := G.induce (S : Set V))
            (v := v')).mp hv'_deg
        have hv : v'.1 ∈ S := v'.2
        have hu : u'.1 ∈ S := u'.2
        have huv : u'.1 ≠ v'.1 := fun h => hvu'.ne.symm (Subtype.ext h)
        have huniq : ∀ w ∈ S, G.Adj v'.1 w → w = u'.1 := fun w hw hadj => by
          have := huniq' ⟨w, hw⟩ hadj
          exact congrArg Subtype.val this
        have hrec := altIndepSumOn_leaf_recurrence G hv hu huv (hScard.symm ▸ hn3) hvu' huniq
        have hTree_sub : (G.induce ((S.erase v'.1 : Finset V) : Set V)).IsTree := by
          have hTree_compl : ((G.induce (S : Set V)).induce ({v'}ᶜ : Set (S : Set V))).IsTree :=
            ⟨hTree.connected.induce_compl_singleton_of_degree_eq_one hv'_deg,
             hTree.isAcyclic.induce _⟩
          let e : ((S.erase v'.1 : Finset V) : Set V) ≃ ({v'}ᶜ : Set (S : Set V)) :=
            { toFun := fun x =>
                ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩,
                 fun h => (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩
              invFun := fun y =>
                ⟨y.1.1, Finset.mem_erase.mpr ⟨fun h => y.2 (Subtype.ext h), y.1.2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          let iso : G.induce ((S.erase v'.1 : Finset V) : Set V) ≃g
              (G.induce (S : Set V)).induce ({v'}ᶜ : Set (S : Set V)) :=
            { toEquiv := e
              map_rel_iff' := Iff.rfl }
          exact (iso.isTree_iff).mpr hTree_compl
        have hcard' : (S.erase v'.1).card = n - 1 := by
          have := Finset.card_erase_add_one hv
          omega
        have hIH := ih (n - 1) (by omega) (S.erase v'.1) hcard' hTree_sub
        have hIH' : altIndepSumOn G (S.erase v'.1) = (-1 : ℤ) ^ (n - 2) := by
          simpa [Nat.sub_sub] using hIH
        rw [hrec, hIH']
        have hexp : n - 1 = (n - 2) + 1 := by omega
        rw [hexp, pow_succ]
        ring

/-- **Theorem 1.4(e), eq. (42)** (`eq:n5-tree`, Universal Tree Identity):
For every finite tree `T` on vertex type `V`,
`F(T) := sum_{U ⊆ V} (-1)^{|V| - |U|} alpha(T[U]) = (-1)^{|V| - 1}`. -/
theorem universal_tree_identity [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) :
    altIndepSum T = (-1 : ℤ) ^ (Fintype.card V - 1) := by
  rw [altIndepSum_eq_altIndepSumOn_univ]
  have hT_univ : (T.induce ((Finset.univ : Finset V) : Set V)).IsTree := by
    let iso : T.induce ((Finset.univ : Finset V) : Set V) ≃g T :=
      { toEquiv :=
          { toFun := Subtype.val
            invFun := fun x => ⟨x, Finset.mem_univ x⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        map_rel_iff' := Iff.rfl }
    exact (iso.isTree_iff).mpr hT
  exact altIndepSumOn_of_isTree T (Fintype.card V) Finset.univ Finset.card_univ hT_univ

/-- Isolated vertex vanishing lifted to `altIndepSum G`: if `|V| >= 2` and `G` has an isolated
vertex, then `F(G) = 0`. -/
theorem altIndepSum_isolated_eq_zero [Fintype V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V) (hiso : ∃ v : V, ∀ w : V, ¬ G.Adj v w) :
    altIndepSum G = 0 := by
  rcases hiso with ⟨v, hv⟩
  rw [altIndepSum_eq_altIndepSumOn_univ]
  exact altIndepSumOn_isolated_eq_zero G (Finset.mem_univ v)
    (by simpa using hcard) (fun w _ => hv w)

/-- Leaf-removal recurrence lifted to `altIndepSum G`: if `|V| >= 3` and `v` is a leaf of `G`
(`G.degree v = 1`), then `F(G) = -F(G[V \ {v}])`. -/
theorem altIndepSum_leaf_recurrence [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V} (hcard : 3 ≤ Fintype.card V) (hleaf : G.degree v = 1) :
    altIndepSum G = -altIndepSum (G.induce ({v}ᶜ : Set V)) := by
  obtain ⟨u, hvu, huniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := G)).mp hleaf
  have hrec := altIndepSumOn_leaf_recurrence G (Finset.mem_univ v) (Finset.mem_univ u)
    hvu.ne.symm (by simpa using hcard) hvu (fun w _ hadj => huniq w hadj)
  rw [altIndepSum_eq_altIndepSumOn_univ, hrec]
  congr 1
  unfold altIndepSumOn altIndepSum
  let emb : ({v}ᶜ : Set V) ↪ V := Function.Embedding.subtype (· ∈ ({v}ᶜ : Set V))
  symm
  refine Finset.sum_nbij (fun U : Finset ({v}ᶜ : Set V) => U.map emb) ?_ ?_ ?_ ?_
  · intro U _
    refine Finset.mem_powerset.mpr fun x hx => ?_
    rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ y.1⟩
  · intro U₁ _ U₂ _ h
    exact Finset.map_injective emb h
  · intro W hW
    have hWsub : W ⊆ Finset.univ.erase v := Finset.mem_powerset.mp hW
    refine ⟨W.subtype (· ∈ ({v}ᶜ : Set V)), Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_subtype, emb, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hxW
      have hxv : x ≠ v := (Finset.mem_erase.mp (hWsub hxW)).1
      exact ⟨⟨x, hxv⟩, hxW, rfl⟩
  · intro U _
    have hcard_compl : Fintype.card ({v}ᶜ : Set V) = (Finset.univ.erase v).card :=
      Fintype.card_of_subtype (Finset.univ.erase v) (fun x => by simp [Finset.mem_erase])
    have halpha : indepNumOn (G.induce ({v}ᶜ : Set V)) U = indepNumOn G (U.map emb) := by
      apply le_antisymm
      · obtain ⟨S, hSU, hS, hcardS⟩ := exists_indepSet_card_eq_indepNumOn (G.induce ({v}ᶜ : Set V)) U
        have hind : G.IsIndepSet ((S.map emb : Finset V) : Set V) := by
          intro x hx y hy hxy
          rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
          rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
          exact hS hx' hy' (fun h => hxy (congrArg emb h))
        have hle := card_le_indepNumOn (Finset.map_subset_map.mpr hSU) hind
        simpa [hcardS] using hle
      · obtain ⟨S, hSU, hS, hcardS⟩ := exists_indepSet_card_eq_indepNumOn G (U.map emb)
        let S' : Finset ({v}ᶜ : Set V) := S.subtype (· ∈ ({v}ᶜ : Set V))
        have hS'sub : S' ⊆ U := by
          intro x hx
          have hxS : x.1 ∈ S := by simpa [S'] using hx
          rcases Finset.mem_map.mp (hSU hxS) with ⟨y, hyU, hyx⟩
          have : y = x := Subtype.ext hyx
          exact this ▸ hyU
        have hS'card : S'.card = S.card := by
          have hall : ∀ x ∈ S, x ∈ ({v}ᶜ : Set V) := fun x hx => by
            rcases Finset.mem_map.mp (hSU hx) with ⟨y, _, rfl⟩
            exact y.2
          rw [Finset.card_subtype, Finset.filter_true_of_mem hall]
        have hind : (G.induce ({v}ᶜ : Set V)).IsIndepSet (S' : Set ({v}ᶜ : Set V)) := by
          intro x hx y hy hxy
          have hxS : x.1 ∈ S := by simpa [S'] using hx
          have hyS : y.1 ∈ S := by simpa [S'] using hy
          exact hS hxS hyS (fun h => hxy (Subtype.ext h))
        have hle := card_le_indepNumOn hS'sub hind
        simpa [hS'card, hcardS] using hle
    rw [hcard_compl, Finset.card_map, halpha]

/-- Any disconnected finite graph `G` (on a nonempty vertex set) satisfies `F(G) = 0`. -/
theorem altIndepSum_disconnected_eq_zero [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hdisc : ¬ G.Connected) :
    altIndepSum G = 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let A : Finset V := Finset.univ.filter (fun w => G.Reachable v₀ w)
  let B : Finset V := Finset.univ.filter (fun w => ¬ G.Reachable v₀ w)
  have hA : A.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, Reachable.refl v₀⟩⟩
  have hB : B.Nonempty := by
    by_contra hBempty
    rw [Finset.not_nonempty_iff_eq_empty] at hBempty
    apply hdisc
    refine ⟨fun u w => ?_⟩
    have hu : G.Reachable v₀ u := by
      by_contra hnu
      have : u ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnu⟩
      simp [hBempty] at this
    have hw : G.Reachable v₀ w := by
      by_contra hnw
      have : w ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hnw⟩
      simp [hBempty] at this
    exact hu.symm.trans hw
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.mem_filter.mp hxB).2 (Finset.mem_filter.mp hxA).2
  have hunion : A ∪ B = Finset.univ := by
    ext x
    simp [A, B, em]
  have hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb hadj =>
    (Finset.mem_filter.mp hb).2 ((Finset.mem_filter.mp ha).2.trans hadj.reachable)
  rw [altIndepSum_eq_altIndepSumOn_univ, ← hunion]
  exact altIndepSumOn_disjoint_union_eq_zero G hdisj hA hB hno

/-- **Exact Forest Dichotomy**: for every nonempty finite forest `H` (`H.IsAcyclic`),
`F(H) = (-1)^{|V(H)| - 1}` if `H` is connected (a tree), and `F(H) = 0` otherwise
(whenever `H` has at least two connected components, including any isolated vertex for `|V| >= 2`). -/
theorem forest_altIndepSum_dichotomy [Fintype V] [Nonempty V] (H : SimpleGraph V)
    (hH : H.IsAcyclic) :
    altIndepSum H = if H.Connected then (-1 : ℤ) ^ (Fintype.card V - 1) else 0 := by
  split_ifs with hconn
  · exact universal_tree_identity H ⟨hconn, hH⟩
  · exact altIndepSum_disconnected_eq_zero H hconn

end AlternatingSum

end SparseIS.UniversalTreeIdentity
