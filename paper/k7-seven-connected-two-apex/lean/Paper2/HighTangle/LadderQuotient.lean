module

public import Paper2.HighTangle.AnnulusQuotient
public import Paper2.HighTangle.RimBlocks
public import Paper2.HandoffLifting

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph OrdinaryPinwheel

variable {V W : Type} {G : SimpleGraph V}

/-- Give each rim path to its start vertex up to its last edge. This makes
a marked minor model from a ladder subdivision with prescribed centres. -/
theorem marked_model_of_ladder_subdivision (S : LadderSubdivision G)
    (centre : Fin 104 → V) (hcentre : ∀ i, centre i ∈ S.interior (.rung i)) :
    ∃ M : MarkedLadderModel G, (∀ i, M.center i = centre i) ∧
      ((⋃ a, M.bag a) ∪ range M.center) ⊆ S.carrier.verts := by
  let R (a : LadderVertex) := S.path (.rim a.1 a.2)
  let B (a : LadderVertex) := walkVertices (R a).dropLast
  have hnil (a : LadderVertex) : ¬ (R a).Nil := by
    intro h
    have he := S.vertex.injective h.eq
    have hidx := congrArg Prod.snd he
    change a.2 = a.2 + 1 at hidx
    omega
  have on_path (a) : B a ⊆ walkVertices (R a) := by
    intro x hx
    change x ∈ (R a).support
    rw [← (R a).support_dropLast_concat (hnil a)]
    exact List.mem_append_left _ hx
  have before_end (a : LadderVertex) : S.vertex (a.1, a.2 + 1) ∉ B a := by
    have h := (S.isPath (.rim a.1 a.2)).support_nodup
    change (R a).support.Nodup at h
    rw [← (R a).support_dropLast_concat (hnil a), List.nodup_append'] at h
    exact fun hm => h.2.2 hm (List.mem_singleton_self _)
  have hInterior (a) {x} (hx : x ∈ B a) (hne : x ≠ S.vertex a) :
      x ∈ S.interior (.rim a.1 a.2) :=
    ⟨on_path a hx, hne, fun he => before_end a (he ▸ hx)⟩
  have apart (a b : LadderVertex) (hab : a ≠ b) : Disjoint (B a) (B b) := by
    refine Set.disjoint_left.2 fun z ha hb => ?_
    by_cases hza : z = S.vertex a
    · by_cases hzb : z = S.vertex b
      · exact hab (S.vertex.injective (hza.symm.trans hzb))
      · have h := hInterior b hb hzb
        exact S.avoidsBranches _ _ h.1 h.2.1 h.2.2 ⟨a, hza.symm⟩
    · have h := hInterior a ha hza
      by_cases hzb : z = S.vertex b
      · exact S.avoidsBranches _ _ h.1 h.2.1 h.2.2 ⟨b, hzb.symm⟩
      · have h' := hInterior b hb hzb
        have hne : LadderEdge.rim a.1 a.2 ≠ .rim b.1 b.2 := by
          intro he
          exact hab (congrArg LadderEdge.start he)
        exact S.privateInteriors hne z h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
  have rung_disj : Pairwise fun i j => Disjoint (walkVertices (S.path (.rung i)))
      (walkVertices (S.path (.rung j))) := by
    intro i j hij
    refine Set.disjoint_left.2 fun x hi hj => ?_
    have classify (k : Fin 104) (hx : x ∈ walkVertices (S.path (.rung k))) :
        x ∈ S.interior (.rung k) ∨ ∃ s : Fin 2, x = S.vertex (s, k) := by
      by_cases hs : x = S.vertex (0, k)
      · exact Or.inr ⟨0, hs⟩
      by_cases ht : x = S.vertex (1, k)
      · exact Or.inr ⟨1, ht⟩
      exact Or.inl ⟨hx, hs, ht⟩
    rcases classify i hi with h | ⟨s, h⟩ <;> rcases classify j hj with h' | ⟨t, h'⟩
    · exact S.privateInteriors (fun he => hij (LadderEdge.rung.inj he))
        x h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2
    · exact S.avoidsBranches _ _ h.1 h.2.1 h.2.2 ⟨(t, j), h'.symm⟩
    · exact S.avoidsBranches _ _ h'.1 h'.2.1 h'.2.2 ⟨(s, i), h.symm⟩
    · exact hij (congrArg Prod.snd (S.vertex.injective (h.symm.trans h')))
  have rim_off_rung (i) (a : LadderVertex) : Disjoint (walkInterior (S.path (.rung i))) (B a) := by
    refine Set.disjoint_left.2 fun z hz hb => ?_
    have hz' : z ∈ S.interior (.rung i) := ⟨hz.1, fun h => hz.2 (Or.inl h), fun h => hz.2 (Or.inr h)⟩
    have hne : z ≠ S.vertex a := fun he => S.avoidsBranches _ _ hz'.1 hz'.2.1 hz'.2.2 ⟨a, he.symm⟩
    have h := hInterior a hb hne
    exact S.privateInteriors (e := .rung i) (f := .rim a.1 a.2) (fun he => LadderEdge.noConfusion he)
      z hz'.1 hz'.2.1 hz'.2.2 h.1 h.2.1 h.2.2
  obtain ⟨M, hM, hsub⟩ := marked_ladder_of_rim_blocks B
    (fun a => (R a).dropLast.connected_induce_support) (fun _ _ => apart _ _)
    (fun s i => ⟨(R (s, i)).penultimate, (R (s, i)).dropLast.end_mem_support,
      S.vertex (s, i + 1), (R (s, i + 1)).dropLast.start_mem_support,
      (R (s, i)).adj_penultimate (hnil (s, i))⟩)
    S.vertex (fun a => (R a).dropLast.start_mem_support) (fun i => S.path (.rung i))
    (fun i => S.isPath (.rung i)) rung_disj rim_off_rung centre
    (fun i => ⟨(hcentre i).1, fun h => h.elim (hcentre i).2.1 (hcentre i).2.2⟩)
  refine ⟨M, hM, hsub.trans ?_⟩
  have carrier (e : LadderEdge) : walkVertices (S.path e) ⊆ S.carrier.verts := by
    intro x hx
    rw [LadderSubdivision.carrier, Subgraph.verts_iSup]
    exact mem_iUnion.2 ⟨e, (S.path e).mem_verts_toSubgraph.2 hx⟩
  exact union_subset (iUnion_subset fun a => (on_path a).trans (carrier (.rim a.1 a.2)))
    (iUnion_subset fun i => carrier (.rung i))

/-- The quotient fibres provide the minor model used for uncontraction.
An uncontracted centre is retained as the same literal host vertex. -/
theorem MarkedLadderModel.pull_back_quotient (f : V → W)
    (connected : ∀ w, (G.induce (f ⁻¹' {w})).Connected)
    (M : MarkedLadderModel (quotientGraph G f)) (mark : Fin 104 → V)
    (fixed : ∀ i, f ⁻¹' {M.center i} = {mark i}) :
    ∃ N : MarkedLadderModel G, (∀ i, N.center i = mark i) ∧
      ((⋃ a, N.bag a) ∪ range N.center) ⊆ f ⁻¹' ((⋃ a, M.bag a) ∪ range M.center) := by
  let Q := quotientGraph G f
  let P : MinorModel Q G := ⟨fun w => f ⁻¹' {w}, connected,
    fun _ _ h => Set.disjoint_left.2 (fun _ ha hb => h (ha.symm.trans hb)), by
      rintro a b ⟨_, x, y, hx, hy, hxy⟩
      exact ⟨x, hx, y, hy, hxy⟩⟩
  have hf (i) : f (mark i) = M.center i := by
    have h : mark i ∈ f ⁻¹' {M.center i} := by rw [fixed i]; exact mem_singleton _
    exact h
  have hinj : Function.Injective mark := fun _ _ h => M.center.injective (by rw [← hf, ← hf, h])
  have hconn (a) : (G.induce (f ⁻¹' M.bag a)).Connected := by
    let U : MinorModel (⊥ : SimpleGraph Unit) Q := ⟨fun _ => M.bag a, fun _ => M.connected a,
      fun _ _ h => (h (Subsingleton.elim _ _)).elim, fun _ _ h => h.elim⟩
    have he : (U.comp P).bag () = f ⁻¹' M.bag a := by
      ext z
      change (∃ w ∈ M.bag a, f z = w) ↔ f z ∈ M.bag a
      simp
    exact he ▸ (U.comp P).connected ()
  refine ⟨⟨fun a => f ⁻¹' M.bag a, hconn,
    fun _ _ h => Set.disjoint_left.2 fun _ hz hw => Set.disjoint_left.1 (M.disjoint h) hz hw,
    ⟨mark, hinj⟩, ?_, ?_, ?_⟩, fun _ => rfl, ?_⟩
  · intro i a h
    apply M.center_outside i a
    change f (mark i) ∈ M.bag a at h
    rwa [hf i] at h
  · intro s i
    obtain ⟨x, hx, y, hy, _, u, v, hu, hv, h⟩ := M.rim s i
    exact ⟨u, show f u ∈ M.bag (s, i) by rwa [hu],
      v, show f v ∈ M.bag (s, i + 1) by rwa [hv], h⟩
  · intro s i
    obtain ⟨x, hx, _, u, v, hu, hv, h⟩ := M.spoke s i
    have he : v ∈ f ⁻¹' {M.center i} := hv
    rw [fixed i] at he
    have he' : v = mark i := he
    exact ⟨u, show f u ∈ M.bag (s, i) by rwa [hu], show G.Adj u (mark i) from he' ▸ h⟩
  · intro z hz
    rcases hz with hz | ⟨i, rfl⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hz
      exact Or.inl (mem_iUnion.2 ⟨a, ha⟩)
    · exact Or.inr ⟨i, (hf i).symm⟩

/-- Apply Norin–Thomas in the original host after uncontracting a ladder
found in the quotient. The centres and their apex edges belong to the host. -/
theorem planar_of_ladder_in_quotient [Finite V] (nt : NT2016_10_2)
    (hc : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (f : V → W) (connected : ∀ w, (G.induce (f ⁻¹' {w})).Connected)
    (S : LadderSubdivision (quotientGraph G f)) (hubs : Fin 2 ↪ V)
    (outside : Disjoint (f '' range hubs) S.carrier.verts) (mark : Fin 104 → V)
    (on_rung : ∀ i, f (mark i) ∈ S.interior (.rung i))
    (fixed : ∀ i, f ⁻¹' {f (mark i)} = {mark i}) (sees : ∀ i j, G.Adj (hubs j) (mark i)) :
    IsPlanar (delete G (range hubs)) := by
  obtain ⟨M, hM, hMs⟩ := marked_model_of_ladder_subdivision S (f ∘ mark) on_rung
  obtain ⟨N, hN, hNs⟩ := M.pull_back_quotient f connected mark (fun i => by rw [hM]; exact fixed i)
  have hOutside : Disjoint (range hubs) ((⋃ a, N.bag a) ∪ range N.center) := by
    refine Set.disjoint_left.2 fun z hz h => ?_
    exact Set.disjoint_left.1 outside ⟨z, hz, rfl⟩ (hMs (hNs h))
  exact planar_of_marked_ladder_model nt hc hfree N hubs hOutside (fun i j => hN i ▸ sees i j)

end Paper2.HighTangle
