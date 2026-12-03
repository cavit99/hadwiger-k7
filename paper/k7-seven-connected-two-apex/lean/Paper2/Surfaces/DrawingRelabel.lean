module

public import Paper2.Surfaces.Drawings

/-! Relabel a simple graph drawing without changing its underlying subset. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set

variable {s : SurfaceKind} {V W : Type} {F : SimpleGraph V} {G : SimpleGraph W}

def SimpleDrawing.relabel (D : SimpleDrawing s G) (e : F ≃g G) : SimpleDrawing s F where
  drawing := D.drawing
  vertex := e.toEquiv.trans D.vertex
  edge := e.mapEdgeSet.trans D.edge
  incident := by
    intro v f
    change (D.vertex (e v)).val ∈ closure (D.edge (e.mapEdgeSet f)).val ↔ _
    rw [D.incident]
    change e v ∈ Sym2.map e f.val ↔ v ∈ f.val
    rw [Sym2.mem_map]
    exact ⟨fun ⟨w, hw, he⟩ => e.injective he ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩

theorem Triangulates.relabel {D : SimpleDrawing s G} (h : Triangulates D) (e : F ≃g G) :
    Triangulates (D.relabel e) := by
  refine ⟨h.1, fun f hf => ?_⟩
  obtain ⟨a,b,c,ab,bc,ca,hab,hbc,hca,eab,ebc,eca,hf⟩ := h.2 f hf
  refine ⟨e.symm a, e.symm b, e.symm c, e.mapEdgeSet.symm ab, e.mapEdgeSet.symm bc,
    e.mapEdgeSet.symm ca, fun he => hab (e.symm.injective he),
    fun he => hbc (e.symm.injective he), fun he => hca (e.symm.injective he), ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | change Sym2.map e.symm _ = _
      first | rw [eab] | rw [ebc] | rw [eca]
      rfl
    | change frontier f =
        closure (D.edge (e.mapEdgeSet (e.mapEdgeSet.symm ab))).val ∪
          closure (D.edge (e.mapEdgeSet (e.mapEdgeSet.symm bc))).val ∪
          closure (D.edge (e.mapEdgeSet (e.mapEdgeSet.symm ca))).val
      simpa only [Equiv.apply_symm_apply] using hf

theorem connected_order_of_iso [Finite V] [Finite W] {k : ℕ}
    (e : F ≃g G) (h : IsKConnected k G) : IsKConnected k F := by
  refine ⟨?_, ?_⟩
  · change k < Nat.card V
    rw [Nat.card_congr e.toEquiv]
    exact h.1
  intro A B hA hB hd hn
  have hdis : Disjoint (e '' A) (e '' B) :=
    hd.image e.injective.injOn (subset_univ A) (subset_univ B)
  have hno (a : W) (ha : a ∈ e '' A) (b : W) (hb : b ∈ e '' B) : ¬ G.Adj a b := by
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    exact fun ha => hn u hu v hv (e.map_adj_iff.mp ha)
  have hk := h.2 (e '' A) (e '' B) (hA.image e) (hB.image e) hdis hno
  rw [← image_union, ← image_compl_eq e.bijective, ncard_image_of_injective _ e.injective] at hk
  exact hk

end Paper2.Surfaces
