module

public import Paper2.ExtNT2016.AdjacentFreeCross

/-! A nonlocal bridge in the adjacent exception supplies a free cross. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- A connected exterior set touching two ladder vertices supplies a
path between them with its whole interior in that set. -/
theorem exists_offLadderPath_through_core {u v : V} {D : Set V}
    (hu : u ∈ S.carrier.verts) (hv : v ∈ S.carrier.verts) (hn : u ≠ v)
    (hD : D ⊆ S.carrier.vertsᶜ) (hconn : (G.induce D).Connected)
    (hstart : ∃ x ∈ D, G.Adj u x) (hfinish : ∃ x ∈ D, G.Adj v x) :
    ∃ Q : OffLadderPath S u v, walkInterior Q.walk ⊆ D := by
  classical
  obtain ⟨a, ha, hua⟩ := hstart
  obtain ⟨b, hb, hvb⟩ := hfinish
  obtain ⟨w⟩ := hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  let E : G.induce D →g G := (Embedding.induce D).toHom
  let p : G.Walk a b := w.toPath.val.map E
  have hpD (x : V) (hx : x ∈ p.support) : x ∈ D := by
    change x ∈ (w.toPath.val.map E).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact z.property
  have hp := w.toPath.property.map (f := E) Subtype.val_injective
  let r := p.cons hua
  let q := r.concat hvb.symm
  have hr : r.IsPath := hp.cons (fun h => hD (hpD u h) hu)
  have hv' : v ∉ r.support := by
    intro h
    rcases List.mem_cons.mp h with he | hw
    · exact hn he.symm
    · exact hD (hpD v hw) hv
  have hq : q.IsPath := hr.concat hv' _
  have hlen : 1 < q.length := by
    change 1 < ((p.cons hua).concat hvb.symm).length
    rw [Walk.length_concat, Walk.length_cons]
    omega
  have hinterior {x : V} (hx : x ∈ q.support) (hxu : x ≠ u) (hxv : x ≠ v) : x ∈ D := by
    change x ∈ ((p.cons hua).concat hvb.symm).support at hx
    rw [Walk.support_concat, Walk.support_cons, List.mem_append, List.mem_singleton, List.mem_cons] at hx
    exact hpD x ((hx.resolve_right hxv).resolve_left hxu)
  exact ⟨⟨q, hq, hu, hv, fun h => by have := h.length_eq_zero; omega,
    fun x hx hxu hxv => hD (hinterior hx hxu hxv), fun h => by omega⟩,
    fun _ h => hinterior h.1 h.2.1 h.2.2⟩

/-- An exterior core may supply the escaping diagonal directly when
its contents avoid the path joining the two original legs. -/
theorem hasK7Minor_of_cyclic_core_escape (v : LadderVertex)
    (B : RetainedVanes S hubs (nonincidentMarks v)) {F : LadderFace}
    (hv : S.vertex v ∈ F.boundary S)
    (o : Fin (F.boundaryList S).length) (q : Fin 4 → Fin (F.boundaryList S).length)
    (hq : StrictMono fun i => cycleOffset o (q i))
    (P : OffLadderPath S ((F.boundaryList S).get (q 0)) ((F.boundaryList S).get (q 2)))
    (hP : ∀ x ∈ P.walk.support, x ∉ range hubs)
    (h₁ : (F.boundaryList S).get (q 1) ∉ P.walk.support)
    (h₃ : (F.boundaryList S).get (q 3) ∉ P.walk.support)
    {e f : LadderEdge} (he : e.incidentTo v) (hf : f.incidentTo v) (hef : e ≠ f)
    (ha : (F.boundaryList S).get (q 0) ∈ segmentVerts S e)
    (hb : (F.boundaryList S).get (q 2) ∈ segmentVerts S f)
    (ha' : (F.boundaryList S).get (q 0) ≠ S.vertex v)
    (hb' : (F.boundaryList S).get (q 2) ≠ S.vertex v)
    (hx : (F.boundaryList S).get (q 1) = S.vertex v ∨
      (F.boundaryList S).get (q 1) ∈ S.interior e ∨ (F.boundaryList S).get (q 1) ∈ S.interior f)
    (hy : (F.boundaryList S).get (q 3) ∉ starVertices S v)
    (D : Set V) (hD : D ⊆ (S.carrier.verts ∪ range hubs)ᶜ) (hconn : (G.induce D).Connected)
    (hdisj : Disjoint D {x | x ∈ P.walk.support})
    (hstart : ∃ x ∈ D, G.Adj ((F.boundaryList S).get (q 1)) x)
    (hfinish : ∃ x ∈ D, G.Adj ((F.boundaryList S).get (q 3)) x) : HasK7Minor G := by
  let x (i : Fin 4) := (F.boundaryList S).get (q i)
  have carrier (i : Fin 4) : x i ∈ S.carrier.verts :=
    F.boundary_subset S ((F.mem_boundaryList S _).mp (List.get_mem _ (q i)))
  have hj : x 1 ≠ x 3 := by
    intro h
    have heq := (List.nodup_iff_injective_get.mp (F.boundaryList_nodup S)) h
    exact (hq (show (1 : Fin 4) < 3 by decide)).ne (congrArg (cycleOffset o) heq)
  obtain ⟨Q, hQ⟩ := exists_offLadderPath_through_core (S := S) (carrier 1) (carrier 3) hj
    (fun _ h hx => hD h (Or.inl hx)) hconn hstart hfinish
  refine hasK7Minor_of_cyclic_escape_pair v B hv o q hq P Q ?_ hP ?_ he hf hef ha hb ha' hb' hx hy
  · apply Set.disjoint_left.mpr
    intro z hz hz'
    by_cases he₁ : z = x 1
    · have h : x 1 ∈ P.walk.support := Eq.mp (congrArg (fun t : V => t ∈ P.walk.support) he₁) hz
      exact h₁ h
    · by_cases he₃ : z = x 3
      · have h : x 3 ∈ P.walk.support := Eq.mp (congrArg (fun t : V => t ∈ P.walk.support) he₃) hz
        exact h₃ h
      · exact Set.disjoint_left.mp hdisj (hQ ⟨hz', he₁, he₃⟩) hz
  · intro z hz hZ
    by_cases he₁ : z = x 1
    · exact Set.disjoint_left.mp B.outside (he₁ ▸ hZ) (carrier 1)
    · by_cases he₃ : z = x 3
      · exact Set.disjoint_left.mp B.outside (he₃ ▸ hZ) (carrier 3)
      · exact hD (hQ ⟨hz, he₁, he₃⟩) (Or.inr hZ)

end Paper2.ExtNT2016
