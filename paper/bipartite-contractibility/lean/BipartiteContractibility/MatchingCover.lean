import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Nat.Find

namespace BipartiteContractibility

open Finset Function

/-- A bipartite graph has a vertex cover with disjoint incident edges joining
each cover vertex to a vertex outside the cover. -/
theorem exists_matched_cover {V : Type*} [Finite V] (G : SimpleGraph V)
    (side : V → Bool) (cross : ∀ ⦃u v⦄, G.Adj u v → side u ≠ side v) :
    ∃ C : Finset V,
      (∀ ⦃u v⦄, G.Adj u v → u ∈ C ∨ v ∈ C) ∧
      ∃ m : {v // v ∈ C} → V, Injective m ∧
        ∀ x, m x ∉ C ∧ G.Adj x (m x) := by
  classical
  letI := Fintype.ofFinite V
  let Cover (C : Finset V) := ∀ ⦃u v⦄, G.Adj u v → u ∈ C ∨ v ∈ C
  have coverExists : ∃ n, ∃ C : Finset V, Cover C ∧ C.card = n :=
    ⟨_, univ, by intro u v _; exact Or.inl (mem_univ _), rfl⟩
  obtain ⟨C, hC, hsize⟩ := Nat.find_spec coverExists
  have minimal {D : Finset V} (hD : Cover D) : C.card ≤ D.card := by
    rw [hsize]
    exact Nat.find_min' coverExists ⟨D, hD, rfl⟩
  have oneShore (b : Bool) :
      ∃ m : {v // v ∈ C ∧ side v = b} → V, Injective m ∧
        ∀ x, m x ∉ C ∧ G.Adj x (m x) := by
    let Shore := {v // v ∈ C ∧ side v = b}
    let neighbours (x : Shore) := univ.filter fun y => y ∉ C ∧ G.Adj x y
    have neighbour_iff {x : Shore} {y : V} :
        y ∈ neighbours x ↔ y ∉ C ∧ G.Adj x y := by simp [neighbours]
    suffices ∀ S : Finset Shore, S.card ≤ (S.biUnion neighbours).card from by
      obtain ⟨m, inj, hm⟩ :=
        (all_card_le_biUnion_card_iff_existsInjective' neighbours).mp this
      exact ⟨m, inj, fun x => neighbour_iff.mp (hm x)⟩
    intro S
    let removed := S.map (⟨Subtype.val, Subtype.val_injective⟩ : Shore ↪ V)
    let added := S.biUnion neighbours
    have removed_mem {v : V} (hv : v ∈ removed) :
        ∃ x ∈ S, (x : V) = v := mem_map.mp hv
    have removed_sub : removed ⊆ C := by
      intro v hv
      obtain ⟨x, _, rfl⟩ := removed_mem hv
      exact x.property.1
    have removed_side {v : V} (hv : v ∈ removed) : side v = b := by
      obtain ⟨x, _, rfl⟩ := removed_mem hv
      exact x.property.2
    have added_mem {v : V} (hv : v ∈ added) : v ∉ C := by
      obtain ⟨x, _, hx⟩ := mem_biUnion.mp hv
      exact (neighbour_iff.mp hx).1
    have replace_endpoint {u v : V} (huv : G.Adj u v) (hu : u ∈ C) :
        u ∈ C \ removed ∨ v ∈ C \ removed ∪ added := by
      by_cases hrem : u ∈ removed
      · right
        by_cases hv : v ∈ C
        · refine mem_union_left _ (mem_sdiff.mpr ⟨hv, fun hvr => ?_⟩)
          exact cross huv ((removed_side hrem).trans (removed_side hvr).symm)
        · obtain ⟨x, hx, rfl⟩ := removed_mem hrem
          exact mem_union_right _ (mem_biUnion.mpr ⟨x, hx, neighbour_iff.mpr ⟨hv, huv⟩⟩)
      · exact Or.inl (mem_sdiff.mpr ⟨hu, hrem⟩)
    have replacement : Cover (C \ removed ∪ added) := by
      intro u v huv
      rcases hC huv with hu | hv
      · rcases replace_endpoint huv hu with h | h
        · exact Or.inl (mem_union_left _ h)
        · exact Or.inr h
      · rcases replace_endpoint huv.symm hv with h | h
        · exact Or.inr (mem_union_left _ h)
        · exact Or.inl h
    have disjoint : Disjoint (C \ removed) added :=
      Finset.disjoint_left.mpr fun _ hx hy => added_mem hy (mem_sdiff.mp hx).1
    have hle := minimal replacement
    rw [card_union_of_disjoint disjoint] at hle
    have hcard := card_sdiff_add_card_eq_card removed_sub
    have hs : removed.card = S.card := card_map _
    change S.card ≤ added.card
    omega
  choose partner injective partner_spec using oneShore
  let sideMember (x : {x // x ∈ C}) : {v // v ∈ C ∧ side v = side x} :=
    ⟨x, x.property, rfl⟩
  let m (x : {x // x ∈ C}) : V := partner (side x) (sideMember x)
  have neighbour (x : {x // x ∈ C}) : m x ∉ C ∧ G.Adj x (m x) :=
    partner_spec (side x) (sideMember x)
  refine ⟨C, hC, m, ?_, neighbour⟩
  intro x y hxy
  have hx := cross (neighbour x).2
  have hy := cross (neighbour y).2
  rw [hxy] at hx
  have bool_eq (a b c : Bool) (hac : a ≠ c) (hbc : b ≠ c) : a = b := by
    cases a <;> cases b <;> cases c <;> simp_all
  have hb : side x = side y := bool_eq _ _ _ hx hy
  have align (b : Bool) (h : side x = b) : m x = partner b ⟨x, x.property, h⟩ := by
    subst b
    rfl
  have hsame : partner (side y) (⟨x, x.property, hb⟩) =
      partner (side y) (sideMember y) := (align (side y) hb).symm.trans hxy
  exact Subtype.ext (congrArg (fun u : {v // v ∈ C ∧ side v = side y} => (u : V))
    (injective (side y) hsame))

end BipartiteContractibility
