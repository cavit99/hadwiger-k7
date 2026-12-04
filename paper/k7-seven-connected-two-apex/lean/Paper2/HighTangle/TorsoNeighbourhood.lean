module

public import Paper2.HighTangle.TorsoExistence

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {marks : Set V}

private theorem AnchoredTorso.eq_anchor_of_mem_bag {T : AnchoredTorso G marks}
    {v : T.Vertex} {u : V} (hu : u ∈ T.model.bag v) (hra : u ∈ range T.anchor) :
    u = T.anchor v := by
  obtain ⟨w, hw⟩ := hra
  have hvw : w = v := by
    by_contra h
    exact Set.disjoint_left.1 (T.model.disjoint h) (T.anchored w) (hw.symm ▸ hu)
  exact hw.symm.trans (congrArg T.anchor hvw)

/-- If all neighbours of a retained anchor survive, its branch set is a
singleton. Any enlargement would need an original edge leaving the anchors. -/
theorem AnchoredTorso.singleton_of_retained_neighbours (T : AnchoredTorso G marks) (v : T.Vertex)
    (hneigh : G.neighborSet (T.anchor v) ⊆ range T.anchor) :
    T.model.bag v = {T.anchor v} := by
  ext u
  refine ⟨fun hu => ?_, fun hu => hu.symm ▸ T.anchored v⟩
  let a : T.model.bag v := ⟨T.anchor v, T.anchored v⟩
  let b : T.model.bag v := ⟨u, hu⟩
  by_contra h
  obtain ⟨p⟩ := (T.model.connected v).preconnected a b
  have hnil : ¬ p.Nil := fun hn => h (congrArg Subtype.val hn.eq).symm
  have e : G.Adj (T.anchor v) p.snd.val := p.adj_snd hnil
  exact e.ne (T.eq_anchor_of_mem_bag p.snd.2 (hneigh e)).symm

/-- An anchor whose neighbours all survive has precisely its original
neighbourhood in the torso, with each incident edge supplied literally. -/
theorem AnchoredTorso.neighbourhood_of_retained_neighbours (T : AnchoredTorso G marks) (v : T.Vertex)
    (hneigh : G.neighborSet (T.anchor v) ⊆ range T.anchor) :
    T.anchor '' T.graph.neighborSet v = G.neighborSet (T.anchor v) := by
  have hs := T.singleton_of_retained_neighbours v hneigh
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, b, hb, e⟩ := T.model.contact hw
    have he : a = T.anchor v := show a ∈ ({T.anchor v} : Set V) from hs ▸ ha
    have e' : G.Adj (T.anchor v) b := he ▸ e
    have he' := T.eq_anchor_of_mem_bag hb (hneigh e')
    exact he' ▸ e'
  · intro hu
    obtain ⟨w, he⟩ := hneigh hu
    exact ⟨w, T.retainsEdges v w (he.symm ▸ hu), he⟩

end Paper2.HighTangle
