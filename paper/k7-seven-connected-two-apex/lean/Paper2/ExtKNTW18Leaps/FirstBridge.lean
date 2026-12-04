module

public import Paper2.ExtKNTW18Leaps.AugmentationShortcuts
public import Paper2.ExtKNTW18Leaps.JumpContacts
import GraphMinor.GM09.Section3c

@[expose] public section

namespace Paper2.ExtKNTW18Leaps.OrderedLinkage

open Set Graph GraphMinor.GM09

variable {V E : Type} {G : Graph V E} {A B A' : Set V} {n : ℕ}

/-- Remove source vertices that are unused by the prescribed linkage.
The ordered spokes are the original walks with the original endpoints. -/
def restrictSources (R : OrderedLinkage G A B n) (hA' : A' ⊆ A)
    (hsource : ∀ i, R.vertex i 0 ∈ A') : OrderedLinkage G A' B n where
  length := R.length
  vertex := R.vertex
  mem_graph := R.mem_graph
  mem_source := fun i j => ⟨fun h => (R.mem_source i j).mp (hA' h), fun h => h ▸ hsource i⟩
  mem_target := R.mem_target

/-- Transfer an augmentation after dropping an ordinary bump from the
source set, as in the last step of KNTW Theorem 4.1. Extend the first
bridge along a section of the omitted bump to its retained boundary
foot. Its other end and the tail of the chain are unchanged. If the
first bridge and the omitted bump avoid a second bump, the new first
bridge avoids it as well. -/
theorem extend_first_bridge_after_source_restriction
    (R : OrderedLinkage G A B n) (hA' : A' ⊆ A) (hsource : ∀ i, R.vertex i 0 ∈ A')
    {x a b y : V} {l : List (V × V)} {D Q : Graph V E} {U : Set V}
    (hchain : R.BridgeChain a y ((a, b) :: l))
    (hD : IsGraphPathWithEnds G D x a) (hQ : IsGraphPathWithEnds G Q a b)
    (hQframe : ∀ z ∈ V(Q), z ≠ a → z ≠ b → z ∉ R.frame)
    (hx : x ∈ A' \ B) (hy : y ∈ B \ A)
    (hfx : ∀ i j, R.vertex i j ≠ x) (hfy : ∀ i j, R.vertex i j ≠ y)
    (hDframe : V(D) ∩ (R.restrictSources hA' hsource).frame ⊆ {x})
    (hDQ : V(D) ∩ V(Q) = {a}) (hDU : Disjoint V(D) U) (hQU : Disjoint V(Q) U) :
    let R' := R.restrictSources hA' hsource
    (∀ i j, R'.vertex i j ≠ x) ∧ (∀ i j, R'.vertex i j ≠ y) ∧
    x ∈ A' \ B ∧ y ∈ B \ A' ∧
    R'.BridgeChain x y ((x, b) :: l) ∧
    ∃ T, IsGraphPathWithEnds G T x b ∧ Disjoint V(T) U ∧
      ∀ z ∈ V(T), z ≠ x → z ≠ b → z ∉ R'.frame := by
  dsimp only
  let R' := R.restrictSources hA' hsource
  have hframe : R'.frame ⊆ R.frame :=
    union_subset_union (union_subset_union hA' Subset.rfl) Subset.rfl
  let T := subgraphUnion G D Q
  have hT : IsGraphPathWithEnds G T x b := hD.subgraphUnion hQ hDQ
  have hTa {z : V} (hz : z ∈ V(T)) (hzx : z ≠ x) (hzb : z ≠ b) : z ∉ R'.frame := by
    intro hzF
    rcases hz with hzD | hzQ
    · exact hzx (hDframe ⟨hzD, hzF⟩)
    · have hza : z ≠ a := fun e => hzx (hDframe ⟨e.symm ▸ hD.right_mem, hzF⟩)
      exact hQframe z hzQ hza hzb (hframe hzF)
  have hlast : ((x, b) :: l).getLast?.map Prod.snd = some y := by
    cases l <;> simpa using hchain.last
  have hback : ((x, b) :: l).IsChain (fun p q => R'.Back p.2 q.1) := by
    change ((x, b) :: l).IsChain (fun p q => R.Back p.2 q.1)
    simpa only [List.isChain_cons] using hchain.backwards
  refine ⟨hfx, hfy, hx, ⟨hy.1, fun h => hy.2 (hA' h)⟩, ⟨rfl, hlast, ?_, hback⟩,
    T, hT, hDU.union_left hQU, fun _ => hTa⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨T, hT, fun _ => hTa⟩
    · obtain ⟨P, hP, hPavoid⟩ := hchain.paths p (List.mem_cons_of_mem _ hp)
      exact ⟨P, hP, fun z hz hne hne' hzF => hPavoid z hz hne hne' (hframe hzF)⟩

/-- Choose a boundary foot of the omitted bump and transfer the chain.
In the four-to-three leap reduction the avoided set is the vertex
set of the other middle bump. -/
theorem extend_first_bridge_along_omitted_bump {S : Society V E} {k : ℕ}
    (L : Leap S k) {i : Fin (k + 1)}
    (R : OrderedLinkage S.G A B n) (hA' : A' ⊆ A) (hsource : ∀ j, R.vertex j 0 ∈ A')
    {a b y : V} {l : List (V × V)} {Q : Graph V E} {U : Set V}
    (hchain : R.BridgeChain a y ((a, b) :: l))
    (ha : a ∈ V(L.path i)) (hQ : IsGraphPathWithEnds S.G Q a b)
    (hQframe : ∀ z ∈ V(Q), z ≠ a → z ≠ b → z ∉ R.frame)
    (hfeet : {L.left i, L.right i} ⊆ A' \ B) (hy : y ∈ B \ A)
    (havoid : ∀ j p, R.vertex j p ∉ V(L.path i)) (hfy : ∀ j p, R.vertex j p ≠ y)
    (hframe : V(L.path i) ∩ (R.restrictSources hA' hsource).frame ⊆ {L.left i, L.right i})
    (hPQ : V(L.path i) ∩ V(Q) = {a})
    (hPU : Disjoint V(L.path i) U) (hQU : Disjoint V(Q) U) :
    ∃ x ∈ ({L.left i, L.right i} : Set V), x ∈ A' \ B ∧
      (∀ j p, (R.restrictSources hA' hsource).vertex j p ≠ x) ∧
      (R.restrictSources hA' hsource).BridgeChain x y ((x, b) :: l) ∧
      ∃ T, IsGraphPathWithEnds S.G T x b ∧ Disjoint V(T) U ∧
        ∀ z ∈ V(T), z ≠ x → z ≠ b → z ∉ (R.restrictSources hA' hsource).frame := by
  obtain ⟨D, x, hD, hDP, hx⟩ := L.exists_jump_stub ha
  have hxP := hDP.vertexSet_mono hD.path.right_mem
  have hDframe : V(D) ∩ (R.restrictSources hA' hsource).frame ⊆ {x} := by
    intro z hz
    exact hD.clean ⟨hz.1, by
      rcases hframe ⟨hDP.vertexSet_mono hz.1, hz.2⟩ with rfl | rfl
      · exact (L.bump i).1.2.2.1
      · exact (L.bump i).1.2.2.2⟩
  have hDQ : V(D) ∩ V(Q) = {a} :=
    subset_antisymm (fun _ hz => hPQ ▸ ⟨hDP.vertexSet_mono hz.1, hz.2⟩)
      (singleton_subset_iff.mpr ⟨hD.path.left_mem, hQ.left_mem⟩)
  obtain ⟨hfx, _, hx', _, hc, hT⟩ := R.extend_first_bridge_after_source_restriction hA'
    hsource hchain hD.path.symm hQ hQframe (hfeet hx) hy
    (fun j p eq => havoid j p (eq.symm ▸ hxP)) hfy hDframe hDQ
    (hPU.mono_left hDP.vertexSet_mono) hQU
  exact ⟨x, hx, hx', hfx, hc, hT⟩

end Paper2.ExtKNTW18Leaps.OrderedLinkage
