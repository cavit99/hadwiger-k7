module

public import Paper2.ExtKNTW18Leaps.AugmentationShortcuts
public import Paper2.ExtKNTW18Leaps.JumpContacts
import GraphMinor.GM09.Section3c

@[expose] public section

namespace Paper2.ExtKNTW18Leaps.OrderedLinkage

open Set Graph GraphMinor.GM09

variable {V E : Type} {G : Graph V E} {A B A' : Set V} {n : ℕ}

/-- Prefixing some of the linkage paths preserves the order of every
backward step. After replacing the first forward path, a chain transfers
provided the new frame is contained in the old frame. -/
theorem BridgeChain.transfer_after_prefixing
    {R : OrderedLinkage G A B n} {T : OrderedLinkage G A' B n}
    {a b x y : V} {l : List (V × V)}
    (hchain : R.BridgeChain a y ((a, b) :: l))
    (horder : ∀ i, ∃ pre : List V, List.ofFn (T.vertex i) = pre ++ List.ofFn (R.vertex i))
    (hframe : T.frame ⊆ R.frame) (hfirst : T.Bridge x b) :
    T.BridgeChain x y ((x, b) :: l) := by
  have back {u v : V} (h : R.Back u v) : T.Back u v := by
    obtain ⟨i, p, q, hpq, rfl, rfl⟩ := h
    obtain ⟨pre, hpre⟩ := horder i
    have hlength := congrArg List.length hpre
    simp only [List.length_ofFn, List.length_append] at hlength
    let index (j : Fin (R.length i + 1)) : Fin (T.length i + 1) :=
      ⟨pre.length + j.val, by have := j.isLt; omega⟩
    have placed (j : Fin (R.length i + 1)) : T.vertex i (index j) = R.vertex i j := by
      have hi : pre.length + j.val < (List.ofFn (T.vertex i)).length := by
        simpa only [List.length_ofFn] using (index j).isLt
      have e := List.getElem_of_eq hpre (i := pre.length + j.val) hi
      simpa only [List.getElem_ofFn, List.getElem_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] using e
    exact ⟨i, index p, index q, Nat.add_lt_add_left hpq _, (placed q).symm, (placed p).symm⟩
  have hb := hchain.backwards.imp (fun _ _ h => back h)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · cases l <;> simpa using hchain.last
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hfirst
    obtain ⟨Q, hQ, hQi⟩ := hchain.paths p (List.mem_cons_of_mem _ hp)
    exact ⟨Q, hQ, fun z hz hleft hright hf => hQi z hz hleft hright (hframe hf)⟩
  · simpa only [List.isChain_cons] using hb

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
