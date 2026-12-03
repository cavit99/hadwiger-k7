module

public import Paper2.ExtNT2016.AdjacentCrossEscape
public import Paper2.ExtNT2016.LocalVaneProtection

/-! Component attachments of a cross path lifted out of a face patch. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- A patch path either stays in the local exterior of a star or reads
an attachment of its exterior component beyond that star, on the same face. -/
theorem lifted_patch_path_local_or_escaping (v : LadderVertex)
    (hS : S.carrier.verts ⊆ (range hubs)ᶜ) {F : LadderFace}
    (A : FaceAllocation (restrictLadder S hS)) {a b : ↥(range hubs)ᶜ}
    (P : OffLadderPath (restrictLadder S hS) a b)
    (R : OffLadderPath S a.val b.val)
    (hR : R.walk.support = P.walk.support.map Subtype.val)
    (hpatch : ∀ x ∈ P.walk.support, x ∈ A.patchVerts F) :
    walkInterior R.walk ⊆ localExterior S hubs v ∨
      ∃ y ∈ F.boundary S, y ∉ starVertices S v ∧
        ∃ D : Set V, D ⊆ (S.carrier.verts ∪ range hubs)ᶜ ∧
          (G.induce D).Connected ∧ (∃ x ∈ D, G.Adj y x) ∧
            ∃ z ∈ D, z ∈ R.walk.support := by
  classical
  by_cases hloc : walkInterior R.walk ⊆ localExterior S hubs v
  · exact Or.inl hloc
  obtain ⟨u, hu, huLoc⟩ := Set.not_subset.mp hloc
  have huS := R.internal_off u hu.1 hu.2.1 hu.2.2
  have huR := hu.1
  rw [hR, List.mem_map] at huR
  obtain ⟨u₀, hu₀, rfl⟩ := huR
  have hu₀F : u₀ ∉ F.boundary (restrictLadder S hS) := fun h =>
    huS ((restrictLadder_mem_carrier S hS _).mp (F.boundary_subset _ h))
  obtain ⟨C, hF, huC⟩ := (hpatch u₀ hu₀).resolve_left hu₀F
  let C' := (exteriorIso S hS).connectedComponentEquiv C
  have huC' : u₀.val ∈ componentVerts C' := (mappedComponent_mem S hS C u₀).mp huC
  have hNot : ¬ componentFeet S (componentVerts C') ⊆ starVertices S v :=
    fun h => huLoc ⟨C', huC', h⟩
  obtain ⟨y, hy, hyStar⟩ := Set.not_subset.mp hNot
  obtain ⟨yS, x, hx, hyx⟩ := hy
  let y₀ : ↥(range hubs)ᶜ := ⟨y, hS yS⟩
  let x₀ : ↥(range hubs)ᶜ := ⟨x, fun h => componentVerts_outside C' hx (Or.inr h)⟩
  have hyAttach : y₀ ∈ componentAttachments (restrictLadder S hS) C :=
    ⟨(restrictLadder_mem_carrier S hS y₀).mpr yS, x₀,
      (mappedComponent_mem S hS C x₀).mpr hx, hyx⟩
  have hyF : y₀ ∈ F.boundary (restrictLadder S hS) := hF ▸ A.component_feet C hyAttach
  have hy' : y ∈ F.boundary S := by
    obtain ⟨e, he, hye⟩ := hyF
    exact ⟨e, he, (restrictLadder_mem_support S hS e y₀).mp hye⟩
  exact Or.inr ⟨y, hy', hyStar, componentVerts C',
    fun _ hz => componentVerts_outside C' hz, componentVerts_connected C',
    ⟨x, hx, hyx⟩, u₀.val, huC', hu.1⟩

end Paper2.ExtNT2016
