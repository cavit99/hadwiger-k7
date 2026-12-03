module

public import Paper2.WhitneyConnectivity
public import GraphMinor.GM14.WhitneyFaces

/-! Reading a Whitney facial circuit as a cycle in the original graph. -/

@[expose] public section

namespace Paper2.WhitneyCircuit

open Set Graph SimpleGraph GraphMinor.Surface

variable {V S : Type} [TopologicalSpace S] {J : SimpleGraph V}
variable {Γ C : Drawing S} {point : V ↪ S}

private def edgeMatches (Γ : Drawing S) (point : V ↪ S) (p : Sym2 V) (e : Set S) : Prop :=
  ∃ x y, p = s(x, y) ∧ Γ.toGraph.IsLink e (point x) (point y)

private theorem edgeMatches_mk {x y : V} {e : Set S} :
    edgeMatches Γ point s(x, y) e ↔ Γ.toGraph.IsLink e (point x) (point y) := by
  constructor
  · rintro ⟨u, v, he, hl⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hl
    · exact hl.symm
  · exact fun h => ⟨x, y, rfl, h⟩

private theorem walk_of_subdrawing (cover : range point = Γ.V)
    (adj : ∀ x y, J.Adj x y ↔ ∃ e, Γ.toGraph.IsLink e (point x) (point y))
    (hsub : C.IsSubdrawing Γ) {u v : S} (W : GraphWalk C.toGraph u v) :
    ∃ x y : V, point x = u ∧ point y = v ∧ ∃ p : J.Walk x y,
      p.support.map point = W.support ∧ List.Forall₂ (edgeMatches Γ point) p.edges W.edges := by
  induction W with
  | @nil u hu =>
    obtain ⟨x, hx⟩ := mem_range.mp (cover.symm ▸ hsub.1 hu)
    exact ⟨x, x, hx, hx, .nil, by simp [GraphWalk.support, hx], .nil⟩
  | @cons u v w e hl rest ih =>
    obtain ⟨y, z, hy, hz, p, hs, he⟩ := ih
    obtain ⟨x, hx⟩ := mem_range.mp (cover.symm ▸ hsub.1 hl.left_mem)
    have hLink : Γ.toGraph.IsLink e (point x) (point y) := by
      rw [hx, hy]
      exact (hsub.isLink_iff hl.edge_mem).mp hl
    refine ⟨x, z, hx, hz, .cons ((adj x y).mpr ⟨e, hLink⟩) p, ?_, ?_⟩
    · simp only [Walk.support_cons, List.map_cons, GraphWalk.support, hx, hs]
    · exact .cons (edgeMatches_mk.mpr hLink) he

private theorem find_right {L : List (Sym2 V)} {R : List (Set S)}
    (h : List.Forall₂ (edgeMatches Γ point) L R) {p : Sym2 V} (hp : p ∈ L) :
    ∃ e ∈ R, edgeMatches Γ point p e := by
  induction h with
  | nil => cases hp
  | @cons p₀ e₀ L R he ht ih =>
    rcases List.mem_cons.mp hp with rfl | hm
    · exact ⟨e₀, List.mem_cons_self, he⟩
    · obtain ⟨e, he, hh⟩ := ih hm
      exact ⟨e, List.mem_cons_of_mem _ he, hh⟩

private theorem find_left {L : List (Sym2 V)} {R : List (Set S)}
    (h : List.Forall₂ (edgeMatches Γ point) L R) {e : Set S} (he : e ∈ R) :
    ∃ p ∈ L, edgeMatches Γ point p e := by
  induction h with
  | nil => cases he
  | @cons p₀ e₀ L R hm ht ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨p₀, List.mem_cons_self, hm⟩
    · obtain ⟨p, hp, hh⟩ := ih he
      exact ⟨p, List.mem_cons_of_mem _ hp, hh⟩

private theorem edges_nodup_of_matches
    (unique : ∀ e f u v, Γ.toGraph.IsLink e u v → Γ.toGraph.IsLink f u v → e = f)
    {L : List (Sym2 V)} {R : List (Set S)}
    (h : List.Forall₂ (edgeMatches Γ point) L R) (hn : R.Nodup) : L.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons p e L R hm ht ih =>
    have hnd := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨?_, ih hnd.2⟩
    intro hp
    obtain ⟨f, hf, hq⟩ := find_right ht hp
    obtain ⟨x, y, rfl, he⟩ := hm
    exact hnd.1 ((unique f e _ _ (edgeMatches_mk.mp hq) he) ▸ hf)

/-- The circuit becomes a genuine simple-graph cycle with exactly the
original vertices and edges represented by the circuit. -/
theorem cycle_of_subdrawing (cover : range point = Γ.V)
    (adj : ∀ x y, J.Adj x y ↔ ∃ e, Γ.toGraph.IsLink e (point x) (point y))
    (unique : ∀ e f u v, Γ.toGraph.IsLink e u v → Γ.toGraph.IsLink f u v → e = f)
    (hC : C.IsCircuit) (hsub : C.IsSubdrawing Γ) :
    ∃ u : V, ∃ p : J.Walk u u, p.IsCycle ∧
      (∀ x : V, x ∈ p.support ↔ point x ∈ C.V) ∧
      ∀ x y : V, s(x, y) ∈ p.edgeSet ↔ ∃ e ∈ C.E, Γ.toGraph.IsLink e (point x) (point y) := by
  obtain ⟨u, W, ⟨hW, he⟩, hpos, hv, hE⟩ := hC
  obtain ⟨x, y, hx, hy, p, hSupp, hEdges⟩ := walk_of_subdrawing cover adj hsub W
  have eq : x = y := point.injective (hx.trans hy.symm)
  subst y
  have hlen : p.length = W.length := (p.length_edges).symm.trans hEdges.length_eq
  have hp : p.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨edges_nodup_of_matches unique hEdges he, ?_, ?_⟩
    · intro h
      rw [h] at hlen
      exact (Nat.ne_of_gt hpos) hlen.symm
    · rw [← hSupp, ← List.map_tail] at hW
      exact List.Nodup.of_map _ hW
  refine ⟨x, p, hp, ?_, ?_⟩
  · intro v
    rw [hv, ← hSupp]
    change v ∈ p.support ↔ point v ∈ p.support.map point
    exact ⟨List.mem_map_of_mem, fun h => by
      obtain ⟨w, hw, he⟩ := List.mem_map.mp h
      exact point.injective he ▸ hw⟩
  · intro v w
    change s(v, w) ∈ p.edges ↔ ∃ e ∈ C.E, Γ.toGraph.IsLink e (point v) (point w)
    constructor
    · intro h
      obtain ⟨e, he', hm⟩ := find_right hEdges h
      exact ⟨e, hE.symm ▸ he', edgeMatches_mk.mp hm⟩
    · rintro ⟨e, he', hl⟩
      obtain ⟨r, hr, v', w', eq, hl'⟩ := find_left hEdges (hE ▸ he')
      rcases Γ.toGraph.eq_or_eq_of_isLink_of_isLink hl' hl with he | he
      · have he : v' = v := point.injective he
        subst v'
        rcases Γ.toGraph.eq_or_eq_of_isLink_of_isLink hl'.symm hl with hw' | hw'
        · have he' : w' = v := point.injective hw'
          subst w'
          exact (J.irrefl ((adj v v).mpr ⟨e, hl'⟩)).elim
        · have he' : w' = w := point.injective hw'
          simpa only [eq, he'] using hr
      · have he : v' = w := point.injective he
        subst v'
        have hv' := Γ.toGraph.eq_or_eq_of_isLink_of_isLink hl'.symm hl
        rcases hv' with hv' | hv'
        · have hw' : w' = v := point.injective hv'
          simpa only [eq, hw', Sym2.eq_swap] using hr
        · have hw' : w' = w := point.injective hv'
          subst w'
          exact (J.irrefl ((adj w w).mpr ⟨e, hl'⟩)).elim

/-- The same cycle has exactly the geometric image of the circuit,
when each edge image is the closure of the corresponding open edge. -/
theorem cycle_of_subdrawing_lines (cover : range point = Γ.V)
    (adj : ∀ x y, J.Adj x y ↔ ∃ e, Γ.toGraph.IsLink e (point x) (point y))
    (unique : ∀ e f u v, Γ.toGraph.IsLink e u v → Γ.toGraph.IsLink f u v → e = f)
    (line : V → V → Set S)
    (line_eq : ∀ x y e, Γ.toGraph.IsLink e (point x) (point y) → line x y = closure e)
    (hC : C.IsCircuit) (hsub : C.IsSubdrawing Γ) :
    ∃ u : V, ∃ p : J.Walk u u, p.IsCycle ∧
      (∀ x y : V, s(x, y) ∈ p.edgeSet ↔ ∃ e ∈ C.E, Γ.toGraph.IsLink e (point x) (point y)) ∧
      {z | ∃ x y, s(x, y) ∈ p.edgeSet ∧ z ∈ line x y} = C.U := by
  obtain ⟨u, p, hp, hVert, hEdge⟩ := cycle_of_subdrawing cover adj unique hC hsub
  refine ⟨u, p, hp, hEdge, ?_⟩
  rw [C.U_eq]
  ext z
  constructor
  · rintro ⟨x, y, hxy, hz⟩
    obtain ⟨e, he, hel⟩ := (hEdge x y).mp hxy
    exact Or.inr (mem_iUnion₂.mpr ⟨e, he, line_eq x y e hel ▸ hz⟩)
  · rintro (hz | hz)
    · obtain ⟨x, rfl⟩ := mem_range.mp (cover.symm ▸ hsub.1 hz)
      have hxn : ¬ p.Nil := hp.not_nil
      obtain ⟨r, hr, hxs⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hxn).mp ((hVert x).mpr hz)
      obtain ⟨y, hxy⟩ := Sym2.mem_iff_exists.mp hxs
      have hxy : s(x, y) ∈ p.edgeSet := hxy ▸ hr
      obtain ⟨e, he, hel⟩ := (hEdge x y).mp hxy
      exact ⟨x, y, hxy, (line_eq x y e hel).symm ▸
        GraphMinor.GM14.Whitney.mem_closure_of_inc ⟨_, hel⟩⟩
    · obtain ⟨e, he, hz⟩ := mem_iUnion₂.mp hz
      obtain ⟨x, y, h⟩ := C.toGraph.exists_isLink_of_mem_edgeSet he
      obtain ⟨a, rfl⟩ := mem_range.mp (cover.symm ▸ hsub.1 h.left_mem)
      obtain ⟨b, rfl⟩ := mem_range.mp (cover.symm ▸ hsub.1 h.right_mem)
      have hl := (hsub.isLink_iff he).mp h
      exact ⟨a, b, (hEdge a b).mpr ⟨e, he, hl⟩, (line_eq a b e hl).symm ▸ hz⟩

end Paper2.WhitneyCircuit
