module

public import Paper2.ExtNT2016.AdjacentCrossCores
public import Paper2.ExtNT2016.CrossLift
public import Paper2.ExtNT2016.ProtectedTriadExchange

/-! Paired tripod cores on the three canonical arms of a circular ladder. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- The canonical outward arm follows a directed segment whose initial
vertex is the given branch. -/
theorem oldArm_getVert_of_start {v : LadderVertex} (e : IncidentEdge v) (r : Bool)
    (h : DirectedSegment.start (e.val, r) = v) :
    (LadderStarArms.oldArm S e).length = (directedPath S (e.val, r)).length ∧
      ∀ k, (LadderStarArms.oldArm S e).getVert k = (directedPath S (e.val, r)).getVert k := by
  cases r
  · change e.val.start = v at h
    simp only [LadderStarArms.oldArm, dite_eq_left h, directedPath, Walk.length_copy, Walk.getVert_copy]
    exact ⟨rfl, fun _ => rfl⟩
  · change e.val.finish = v at h
    have hn : e.val.start ≠ v := fun he => LadderEdge.ends_ne e.val (he.trans h.symm)
    simp only [LadderStarArms.oldArm, dite_eq_right hn, directedPath, Walk.length_copy, Walk.getVert_copy]
    exact ⟨rfl, fun _ => rfl⟩

/-- When a face segment is followed towards the branch its offsets are
reversed along the canonical outward arm. -/
theorem oldArm_getVert_of_finish {v : LadderVertex} (e : IncidentEdge v) (r : Bool)
    (h : DirectedSegment.finish (e.val, r) = v) :
    (LadderStarArms.oldArm S e).length = (directedPath S (e.val, r)).length ∧
      ∀ k ≤ (directedPath S (e.val, r)).length,
        (LadderStarArms.oldArm S e).getVert ((directedPath S (e.val, r)).length - k) =
          (directedPath S (e.val, r)).getVert k := by
  cases r
  · have hs : DirectedSegment.start (e.val, true) = v := h
    obtain ⟨hlen, hget⟩ := oldArm_getVert_of_start (S := S) e true hs
    change (LadderStarArms.oldArm S e).length = (S.path e.val).reverse.length at hlen
    refine ⟨hlen.trans (Walk.length_reverse _), ?_⟩
    intro k hk
    change k ≤ (S.path e.val).length at hk
    rw [hget]
    change (S.path e.val).reverse.getVert ((S.path e.val).length - k) = (S.path e.val).getVert k
    rw [Walk.getVert_reverse, Nat.sub_sub_self hk]
  · have hs : DirectedSegment.start (e.val, false) = v := h
    obtain ⟨hlen, hget⟩ := oldArm_getVert_of_start (S := S) e false hs
    refine ⟨hlen.trans (Walk.length_reverse _).symm, ?_⟩
    intro k _
    rw [hget]
    change (S.path e.val).getVert ((S.path e.val).reverse.length - k) =
      (S.path e.val).reverse.getVert k
    rw [Walk.getVert_reverse, Walk.length_reverse]

/-- An adjacent cross whose interiors stay in the local exterior gives
the initial cores for the extremal argument at its branch. -/
theorem exists_adjacent_cross_star_seed (s : Fin 2) (i : Fin 104)
    (σ : Fin 3 ≃ Fin 3) (p : ∀ j, Fin ((starArmAt S s i j).length + 1))
    (hp : (p (σ 2)).val = 0)
    {a b : ℕ} (ha : 0 < a) (ha' : a < (p (σ 0)).val)
    (hb : 0 < b) (hb' : b < (p (σ 1)).val)
    (P : OffLadderPath S ((starArmAt S s i (σ 0)).getVert a)
      ((starArmAt S s i (σ 1)).getVert (p (σ 1)).val))
    (Q : OffLadderPath S ((starArmAt S s i (σ 1)).getVert b)
      ((starArmAt S s i (σ 0)).getVert (p (σ 0)).val))
    (hPQ : Disjoint {x | x ∈ P.walk.support} {x | x ∈ Q.walk.support})
    (hP : walkInterior P.walk ⊆ localExterior S hubs (s, i + 1))
    (hQ : walkInterior Q.walk ⊆ localExterior S hubs (s, i + 1)) :
    ∃ C : TripodCores G (fun j => (starArmAt S s i j).getVert (p j).val)
        (starVertices S (s, i + 1) ∪ localExterior S hubs (s, i + 1)),
      Disjoint C.first (tripodOuterTails (starArmAt S s i) p) ∧
        Disjoint C.second (tripodOuterTails (starArmAt S s i) p) := by
  let W := starArmAt S s i
  have hstar (j : Fin 3) : {x | x ∈ (W j).support} ⊆ starVertices S (s, i + 1) := by
    intro x hx
    exact ⟨_, (starEdgeAt s i j).property, (starArmAt_mem S s i j x).mp hx⟩
  have hcarrier (j : Fin 3) : {x | x ∈ (W j).support} ⊆ S.carrier.verts := by
    intro x hx
    exact segment_subset S _ ((starArmAt_mem S s i j x).mp hx)
  have hcontact {u v : V} (R : OffLadderPath S u v) (j : Fin 3)
      (x : V) (hx : x ∈ R.walk.dropLast.support) (hxW : x ∈ (W j).support) : x = u := by
    have he := Set.ext_iff.mp (walkPrefix_eq R.walk R.isPath R.nontrivial) x
    obtain hx' | hx' := he.mp hx
    · exact hx'
    · exact (R.internal_off x hx'.1 hx'.2.1 hx'.2.2 (hcarrier j hxW)).elim
  have hlocal (j : Fin 3) (m : ℕ) {v : V} (R : OffLadderPath S ((W j).getVert m) v)
      (hR : walkInterior R.walk ⊆ localExterior S hubs (s, i + 1)) :
      walkPrefixVerts R.walk ⊆ starVertices S (s, i + 1) ∪ localExterior S hubs (s, i + 1) := by
    intro x hx
    have he := Set.ext_iff.mp (walkPrefix_eq R.walk R.isPath R.nontrivial) x
    obtain hx' | hx' := he.mp hx
    · have h : x = (W j).getVert m := hx'
      exact Or.inl (h.symm ▸ hstar j ((W j).getVert_mem_support m))
    · exact Or.inr (hR hx')
  exact exists_tripod_cores_of_adjacent_cross W (starArmAt_path S s i) (starArmAt_meet S s i)
    σ p hp ha ha' hb hb' P.walk Q.walk P.nontrivial Q.nontrivial hPQ
    (hcontact P) (hcontact Q) (fun j => (hstar j).trans subset_union_left)
    (hlocal (σ 0) a P hP) (hlocal (σ 1) b Q hQ)

end Paper2.ExtNT2016
