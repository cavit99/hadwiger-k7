module

public import Paper2.ExtNT2016.RigidBridges
public import Paper2.ExtNT2016.DeletedLadder
public import Paper2.ExtNT2016.BridgeRegions
import Paper2.ExtNT2016.Reduction

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

def exteriorIso (S : LadderSubdivision G) {Z : Set V} (h : S.carrier.verts ⊆ Zᶜ) :
    delete (delete G Z) (restrictLadder S h).carrier.verts ≃g
      delete G (S.carrier.verts ∪ Z) where
  toFun x := ⟨x.val.val, fun hz => hz.elim
    (fun hx => x.property ((restrictLadder_mem_carrier S h x.val).mpr hx)) x.val.property⟩
  invFun x := ⟨⟨x.val, fun hx => x.property (Or.inr hx)⟩,
    fun hx => x.property (Or.inl ((restrictLadder_mem_carrier S h _).mp hx))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem mappedComponent_mem (S : LadderSubdivision G) {Z : Set V}
    (h : S.carrier.verts ⊆ Zᶜ) (C : LadderComponent (restrictLadder S h)) (x : ↥Zᶜ) :
    x ∈ componentVerts C ↔
      x.val ∈ componentVerts ((exteriorIso S h).connectedComponentEquiv C) := by
  let φ := exteriorIso S h
  let f := C.isoEquivSupp φ
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨(f ⟨a, ha⟩).val, (f ⟨a, ha⟩).property, congrArg Subtype.val he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨(f.symm ⟨a, ha⟩).val, (f.symm ⟨a, ha⟩).property, Subtype.ext he⟩

theorem mappedComponent_attachment (S : LadderSubdivision G) {Z : Set V}
    (h : S.carrier.verts ⊆ Zᶜ) (C : LadderComponent (restrictLadder S h)) (x : ↥Zᶜ) :
    x ∈ componentAttachments (restrictLadder S h) C ↔
      x.val ∈ componentFeet S (componentVerts ((exteriorIso S h).connectedComponentEquiv C)) := by
  let D := (exteriorIso S h).connectedComponentEquiv C
  change (x ∈ (restrictLadder S h).carrier.verts ∧
      ∃ y : ↥Zᶜ, y ∈ componentVerts C ∧ G.Adj x.val y.val) ↔
    (x.val ∈ S.carrier.verts ∧ ∃ y, y ∈ componentVerts D ∧ G.Adj x.val y)
  rw [restrictLadder_mem_carrier]
  refine and_congr_right (fun _ => ⟨?_, ?_⟩)
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y.val, (mappedComponent_mem S h C y).mp hy, hxy⟩
  · rintro ⟨y, hy, hxy⟩
    let z : ↥Zᶜ := ⟨y, fun hyZ => componentVerts_outside D hy (Or.inr hyZ)⟩
    exact ⟨z, (mappedComponent_mem S h C z).mpr hy, hxy⟩

private theorem rigidFeet_restrict (S : LadderSubdivision G) {Z A : Set V}
    (h : S.carrier.verts ⊆ Zᶜ) (ha : A ⊆ S.carrier.verts) {B : Set ↥Zᶜ}
    (he : ∀ x : ↥Zᶜ, x ∈ B ↔ x.val ∈ A) (hr : RigidFeet S A) :
    RigidFeet (restrictLadder S h) B := by
  intro e
  obtain ⟨x, hx, hxe⟩ := hr e
  let y : ↥Zᶜ := ⟨x, h (ha hx)⟩
  exact ⟨y, (he y).mpr hx, fun hy => hxe ((restrictLadder_mem_support S h e y).mp hy)⟩

/-- The component bridges and chords remain rigid on the vertex type
of the graph with the two hubs deleted. -/
theorem rigid_bridges_off_hubs {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}
    (M : FeasibleMould S hubs) (hr : RigidLadder S hubs) :
    let T := ladderOffHubs S hubs M
    (∀ C : LadderComponent T, RigidFeet T (componentAttachments T C)) ∧
      ∀ ⦃u v⦄, LadderChord T u v → RigidFeet T ({u, v} : Set ↥(range hubs)ᶜ) := by
  let h : S.carrier.verts ⊆ (range hubs)ᶜ := fun _ hx hy => Set.disjoint_left.mp M.outside hy hx
  rw [ladderOffHubs_eq_restrict S hubs M h]
  dsimp only
  constructor
  · intro C
    let C' := (exteriorIso S h).connectedComponentEquiv C
    exact rigidFeet_restrict S h (fun _ hx => hx.1) (mappedComponent_attachment S h C) (hr.1 C')
  · intro u v hu
    obtain ⟨hu, hv, huv, hNot⟩ := hu
    have hu' := (restrictLadder_mem_carrier S h u).mp hu
    have hv' := (restrictLadder_mem_carrier S h v).mp hv
    have hn' := fun hAdj => hNot ((restrictLadder_adj_carrier S h u v).mpr hAdj)
    refine rigidFeet_restrict S h (A := {u.val, v.val}) ?_ ?_ (hr.2 hu' hv' huv hn')
    · rintro x (rfl | rfl)
      · exact hu'
      · exact hv'
    · intro x
      exact or_congr (Subtype.ext_iff : x = u ↔ x.val = u.val)
        (Subtype.ext_iff : x = v ↔ x.val = v.val)

/-- The remaining planarity assertion can be restricted to full casts
on ladders whose bridges are all rigid after deletion of the hubs. -/
def RigidFullCastPlanarity : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (S : LadderSubdivision G)
    (hubs : Fin 2 ↪ V) (M : FeasibleMould S hubs),
    (∀ i a, FullLink S.carrier (range hubs) (M.link i a)) →
      RigidLadder S hubs → IsKConnected 6 G → (¬ HasK7Minor G) →
        IsPlanar (delete G (range hubs))

theorem nt2016_10_2_iff_rigidFullCastPlanarity : NT2016_10_2 ↔ RigidFullCastPlanarity := by
  constructor
  · intro h V _ G S hubs M _ _ hc hf
    exact (h G S hubs hc ⟨M⟩).resolve_right hf
  · intro h
    apply nt2016_10_2_iff_fullCastPlanarity.mpr
    intro V _ G S hubs M _ hc hf
    obtain ⟨T, _, ⟨N, hN⟩, hT⟩ := exists_fullCast_rigid_ladder M hc hf
    exact h G T hubs N hN hT hc hf

/-- In a four-connected ambient graph, each exterior component has
at least four distinct attachments. -/
theorem four_le_component_feet [Finite V] (S : LadderSubdivision G)
    (hc : IsKConnected 4 G) (C : LadderComponent S) :
    4 ≤ (componentAttachments S C).ncard := by
  by_cases hout : ∃ x ∈ S.carrier.verts, x ∉ componentAttachments S C
  · obtain ⟨x, hx, hx'⟩ := hout
    let A := componentVerts C
    let X := componentAttachments S C
    let B := (A ∪ X)ᶜ
    have hA : A.Nonempty := by
      obtain ⟨v, hv⟩ := C.nonempty_supp
      exact ⟨v.val, v, hv, rfl⟩
    have hB : B.Nonempty :=
      ⟨x, fun h => h.elim (fun ha => componentVerts_outside C ha hx) hx'⟩
    have hd : Disjoint A B := Set.disjoint_left.mpr (fun _ ha hb => hb (Or.inl ha))
    have hsep := hc.2 A B hA hB hd (by
      intro u hu v hv huv
      by_cases hvS : v ∈ S.carrier.verts
      · exact hv (Or.inr ⟨hvS, u, hu, huv.symm⟩)
      · exact hv (Or.inl (exterior_neighbor_in_component S hu hvS huv)))
    apply hsep.trans (ncard_le_ncard ?_)
    intro v hv
    by_contra hx
    exact hv (Or.inr (fun hu => hu.elim (fun h' => hv (Or.inl h')) hx))
  · have hsub : range S.vertex ⊆ componentAttachments S C := by
      rintro _ ⟨v, rfl⟩
      by_contra h
      exact hout ⟨S.vertex v, branch_mem_carrier S v, h⟩
    have hcard : 4 ≤ (range S.vertex).ncard := by
      rw [Set.ncard_range_of_injective S.vertex.injective]
      change 4 ≤ Nat.card (Fin 2 × Fin 104)
      rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
      decide
    exact hcard.trans (ncard_le_ncard hsub)

end Paper2.ExtNT2016
