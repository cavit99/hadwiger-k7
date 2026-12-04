module

public import Paper2.Surfaces.TWRendition
import GraphMinor.GM09.Section2e

public section

namespace Paper2.ExtTW2022

open Graph GraphMinor Paper2.Surfaces Set SimpleGraph Surface

/-- Replace each oriented link of a labelled walk by a walk in a simple graph. -/
@[expose] def expandGraphWalk {A E V : Type} {K : Graph A E} {G : SimpleGraph V}
    (f : A → V) (piece : ∀ ⦃e a b⦄, K.IsLink e a b → G.Walk (f a) (f b)) :
    ∀ ⦃a b⦄, GraphWalk K a b → G.Walk (f a) (f b)
  | _, _, .nil _ => .nil
  | _, _, .cons h W => (piece h).append (expandGraphWalk f piece W)

private theorem walk_support_eq_cons {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) : p.support = a :: p.support.tail := by
  cases p <;> rfl

private theorem walk_tail_set_of_path {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hLen : 0 < p.length) :
    {v | v ∈ p.support.tail} = {b} ∪ (twWalkVertices p \ {a, b}) := by
  have hab : a ≠ b := by
    intro h
    have he : 0 = p.length := hp.getVert_injOn (show 0 ≤ p.length from Nat.zero_le _)
      (show p.length ≤ p.length from le_rfl) (p.getVert_zero.trans (h.trans p.getVert_length.symm))
    exact hLen.ne he
  have hA : a ∉ p.support.tail := by
    have h := hp.support_nodup
    rw [walk_support_eq_cons p] at h
    exact (List.nodup_cons.mp h).1
  ext v
  constructor
  · intro hv
    by_cases he : v = b
    · exact Or.inl he
    · exact Or.inr ⟨List.mem_of_mem_tail hv,
        fun h => h.elim (fun h => hA (h ▸ hv)) he⟩
  · rintro (rfl | ⟨hv, hn⟩)
    · have h := p.end_mem_support
      rw [walk_support_eq_cons p, List.mem_cons] at h
      exact h.resolve_left hab.symm
    · change v ∈ p.support at hv
      rw [walk_support_eq_cons p, List.mem_cons] at hv
      exact hv.resolve_left (fun h => hn (Or.inl h))

/-- Expanding a simple closed labelled walk gives a graph cycle when
the replacement interiors and edges are disjoint. The conclusion
retains all mapped vertices and all edges of the replacement paths. -/
theorem expandGraphWalk_isCycle {A E V : Type} {K : Graph A E} {G : SimpleGraph V}
    {u : A} (W : GraphWalk K u u) (hW : W.IsSimpleClosed) (hWLen : 0 < W.length)
    (f : A → V) (hInj : InjOn f {a | a ∈ W.support})
    (I : E → Set V) (L : E → Set (Sym2 V))
    (piece : ∀ ⦃e a b⦄, K.IsLink e a b → G.Walk (f a) (f b))
    (hPiece : ∀ ⦃e a b⦄ (h : K.IsLink e a b), e ∈ W.edges →
      (piece h).IsPath ∧ 0 < (piece h).length ∧
        twWalkVertices (piece h) \ {f a, f b} = I e ∧ (piece h).edgeSet = L e)
    (hAway : ∀ e ∈ W.edges, Disjoint (I e) (f '' {a | a ∈ W.support}))
    (hIDis : ∀ ⦃e e'⦄, e ∈ W.edges → e' ∈ W.edges → e ≠ e' → Disjoint (I e) (I e'))
    (hLDis : ∀ ⦃e e'⦄, e ∈ W.edges → e' ∈ W.edges → e ≠ e' → Disjoint (L e) (L e')) :
    (expandGraphWalk f piece W).IsCycle ∧
      twWalkVertices (expandGraphWalk f piece W) = (f '' {a | a ∈ W.support}) ∪ ⋃ e ∈ {e | e ∈ W.edges}, I e ∧
      (expandGraphWalk f piece W).edgeSet = ⋃ e ∈ {e | e ∈ W.edges}, L e := by
  have hConsUnion {B : Type} (g : E → Set B) (e : E) (es : List E) :
      (⋃ k ∈ {k | k ∈ e :: es}, g k) = g e ∪ ⋃ k ∈ {k | k ∈ es}, g k := by
    ext z
    constructor
    · intro hz
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp hz
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Or.inl hzk
      · exact Or.inr (mem_iUnion₂.mpr ⟨k, hk, hzk⟩)
    · rintro (hz | hz)
      · exact mem_iUnion₂.mpr ⟨e, List.mem_cons_self, hz⟩
      · obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp hz
        exact mem_iUnion₂.mpr ⟨k, List.mem_cons_of_mem _ hk, hzk⟩
  have hAux : ∀ {a b} (w : GraphWalk K a b), w.support ⊆ W.support → w.edges ⊆ W.edges →
      let q := expandGraphWalk f piece w
      ({v | v ∈ q.support.tail} : Set V) = (f '' {v | v ∈ w.support.tail}) ∪ ⋃ e ∈ {e | e ∈ w.edges}, I e ∧
      q.edgeSet = ⋃ e ∈ {e | e ∈ w.edges}, L e ∧
      (w.support.tail.Nodup → w.edges.Nodup → q.support.tail.Nodup ∧ q.edges.Nodup) := by
    intro a b w
    induction w with
    | nil _ =>
      intro _ _
      simp [expandGraphWalk, GraphWalk.support, GraphWalk.edges, Walk.edgeSet]
    | @cons a b c e h r ih =>
      intro hS hE
      have hrS : r.support ⊆ W.support := fun z hz => hS (List.mem_cons_of_mem _ hz)
      have hrE : r.edges ⊆ W.edges := fun z hz => hE (List.mem_cons_of_mem _ hz)
      have heW : e ∈ W.edges := hE List.mem_cons_self
      obtain ⟨hTail, hEdges, hNodup⟩ := ih hrS hrE
      obtain ⟨hp, hpLen, hInterior, hpEdges⟩ := hPiece h heW
      let p := piece h
      let q := expandGraphWalk f piece r
      change ({v | v ∈ (p.append q).support.tail} : Set V) =
        (f '' {v | v ∈ (GraphWalk.cons h r).support.tail}) ∪ ⋃ e' ∈ {e' | e' ∈ (GraphWalk.cons h r).edges}, I e' ∧
        (p.append q).edgeSet = ⋃ e' ∈ {e' | e' ∈ (GraphWalk.cons h r).edges}, L e' ∧
        ((GraphWalk.cons h r).support.tail.Nodup → (GraphWalk.cons h r).edges.Nodup →
          (p.append q).support.tail.Nodup ∧ (p.append q).edges.Nodup)
      have hpTail := (walk_tail_set_of_path p hp hpLen).trans
        (congrArg (fun s : Set V => {f b} ∪ s) hInterior)
      have hAppend : (p.append q).support.tail = p.support.tail ++ q.support.tail := by
        rw [Walk.support_append, walk_support_eq_cons p]
        rfl
      have hbV : b ∈ W.support := hrS r.start_mem_support
      have hTailSet : ({v | v ∈ q.support.tail} : Set V) =
          (f '' {v | v ∈ r.support.tail}) ∪ ⋃ e' ∈ {e' | e' ∈ r.edges}, I e' := hTail
      have hEdgesSet : q.edgeSet = ⋃ e' ∈ {e' | e' ∈ r.edges}, L e' := hEdges
      refine ⟨?_, ?_, ?_⟩
      · rw [hAppend, GraphWalk.support_cons, List.tail_cons, GraphWalk.edges_cons, hConsUnion]
        have hLists : ({v | v ∈ p.support.tail ++ q.support.tail} : Set V) =
            {v | v ∈ p.support.tail} ∪ {v | v ∈ q.support.tail} := by
          ext v
          exact List.mem_append
        rw [hLists, hpTail, hTailSet, r.support_eq_cons]
        have hMap : (f '' {v | v ∈ b :: r.support.tail}) = {f b} ∪ f '' {v | v ∈ r.support.tail} := by
          rw [show ({v | v ∈ b :: r.support.tail} : Set A) = {b} ∪ {v | v ∈ r.support.tail} by
            ext v; exact List.mem_cons]
          rw [image_union, image_singleton]
        rw [hMap]
        ext v
        simp only [mem_union]
        tauto
      · rw [GraphWalk.edges_cons, hConsUnion]
        have hLists : (p.append q).edgeSet = p.edgeSet ∪ q.edgeSet := by
          ext z
          change z ∈ (p.append q).edges ↔ z ∈ p.edges ∨ z ∈ q.edges
          rw [Walk.edges_append, List.mem_append]
        rw [hLists, hpEdges, hEdgesSet]
      · intro hV hEN
        have hRN : r.support.Nodup := hV
        have hET : (e :: r.edges).Nodup := hEN
        obtain ⟨heOff, hrEN⟩ := List.nodup_cons.mp hET
        have hRT := (List.tail_sublist _).nodup hRN
        have hBOff : b ∉ r.support.tail := by
          rw [r.support_eq_cons] at hRN
          exact (List.nodup_cons.mp hRN).1
        obtain ⟨hqN, hqE⟩ := hNodup hRT hrEN
        have hVDis : p.support.tail.Disjoint q.support.tail := by
          refine List.disjoint_left.mpr fun v hv hv' => ?_
          have hvP : v ∈ ({f b} ∪ I e) := hpTail ▸ hv
          have hvQ : v ∈ (f '' {a | a ∈ r.support.tail}) ∪ ⋃ e' ∈ {e' | e' ∈ r.edges}, I e' :=
            hTailSet ▸ hv'
          rcases hvP with heq | hInt
          · change v = f b at heq
            subst v
            rcases hvQ with ⟨z, hz, heq⟩ | hvQ
            · have hzW : z ∈ W.support := hrS (List.mem_of_mem_tail hz)
              exact hBOff (hInj hzW hbV heq ▸ hz)
            · obtain ⟨j, hj, hvJ⟩ := mem_iUnion₂.mp hvQ
              exact Set.disjoint_left.mp (hAway j (hrE hj)) hvJ ⟨b, hbV, rfl⟩
          · rcases hvQ with ⟨z, hz, rfl⟩ | hvQ
            · exact Set.disjoint_left.mp (hAway e heW) hInt ⟨z, hrS (List.mem_of_mem_tail hz), rfl⟩
            · obtain ⟨j, hj, hvJ⟩ := mem_iUnion₂.mp hvQ
              exact Set.disjoint_left.mp (hIDis heW (hrE hj) (fun heq => heOff (heq.symm ▸ hj))) hInt hvJ
        have hEDis : p.edges.Disjoint q.edges := by
          refine List.disjoint_left.mpr fun z hz hz' => ?_
          have hzL : z ∈ L e := hpEdges ▸ hz
          have hzU : z ∈ ⋃ e' ∈ {e' | e' ∈ r.edges}, L e' := hEdgesSet ▸ hz'
          obtain ⟨j, hj, hzJ⟩ := mem_iUnion₂.mp hzU
          exact Set.disjoint_left.mp (hLDis heW (hrE hj) (fun heq => heOff (heq.symm ▸ hj))) hzL hzJ
        rw [hAppend, Walk.edges_append]
        exact ⟨((List.tail_sublist _).nodup hp.support_nodup).append hqN hVDis,
          hp.isTrail.edges_nodup.append hqE hEDis⟩
  let q := expandGraphWalk f piece W
  obtain ⟨hTail, hE, hN⟩ := hAux W (fun _ h => h) (fun _ h => h)
  obtain ⟨hVN, hEN⟩ := hN hW.1 hW.2
  have hNe : q ≠ .nil := by
    intro heq
    cases W with
    | nil _ => simp [GraphWalk.length] at hWLen
    | cons h r =>
      have he := congrArg Walk.length heq
      have hP := (hPiece h (by exact List.mem_cons_self)).2.1
      change ((piece h).append (expandGraphWalk f piece r)).length = 0 at he
      rw [Walk.length_append] at he
      omega
  refine ⟨(Walk.isCycle_def q).mpr ⟨(Walk.isTrail_def q).mpr hEN, hNe, hVN⟩, ?_, hE⟩
  have hQ : twWalkVertices q = {f u} ∪ {z | z ∈ q.support.tail} := by
    ext z
    change z ∈ q.support ↔ (z = f u ∨ z ∈ q.support.tail)
    rw [walk_support_eq_cons q, List.mem_cons]
    rfl
  have hSrc : (f '' {a | a ∈ W.support}) = {f u} ∪ (f '' {a | a ∈ W.support.tail}) := by
    rw [show ({a | a ∈ W.support} : Set A) = {u} ∪ {a | a ∈ W.support.tail} by
      ext a; rw [W.support_eq_cons]; exact List.mem_cons]
    rw [image_union, image_singleton]
  rw [hQ, hTail, hSrc, union_assoc]

end Paper2.ExtTW2022
