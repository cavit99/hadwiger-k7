module

public import Paper2.ExtHT2018.CrossEscape

/-! Splicing a rooted complete minor in a facial patch into the exterior mesh. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F F' : SimpleGraph U} {G : SimpleGraph V}

/-- Forget some edges while retaining the branch vertex and segment maps. -/
def restrictEdges (M : Subdivision F G) (h : F' ≤ F) : Subdivision F' G where
  branch := M.branch
  path := fun {_ _} e => M.path (h e)
  isPath := fun {_ _} e => M.isPath (h e)
  reverse := fun {_ _} e => M.reverse (h e)
  no_inner_branch := fun {_ _} e => M.no_inner_branch (h e)
  disjoint_paths := fun {_ _ _ _} e e' => M.disjoint_paths (h e) (h e')

/-- Every vertex of a subdivision is either a branch vertex or is internal
to one of the segments. A selected end of that segment can own the vertex
in a minor model. -/
theorem exists_minorModel_at_end [Finite U] (M : Subdivision F G) {u v : U}
    (h : F.Adj u v) {y : V} (hy : y ∈ (M.path h).support) (hn : y ≠ M.branch v) :
    ∃ N : MinorModel F G, (∀ i, M.branch i ∈ N.bag i ∧ N.bag i ⊆ (M.image ⊤).verts) ∧
      y ∈ N.bag u := by
  classical
  let code := Finite.equivFin U
  let priority (w : U) : ℕ := if w = u then 0 else Nat.card U
  let rank (w : U) := priority w + (code w).val
  have hinj : Function.Injective rank := by
    intro a b he
    have ha := (code a).isLt
    have hb := (code b).isLt
    change rank a = rank b at he
    apply code.injective
    apply Fin.ext
    by_cases h₁ : a = u <;> by_cases h₂ : b = u <;>
      simp only [rank, priority, h₁, h₂, ite_true, ite_false] at he
    · rw [h₁, h₂]
    all_goals omega
  let _ := LinearOrder.lift' rank hinj
  have huv : u < v := by
    change rank u < rank v
    have ht := (code u).isLt
    simp only [rank, priority, ite_true, h.ne.symm, ite_false]
    omega
  obtain ⟨N, hN, hN'⟩ := M.exists_minorModel_ordered
  exact ⟨N, hN, hN' h huv y hy hn⟩

end Paper2.Surfaces.HegdeThomas.Subdivision

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {V : Type} {G : SimpleGraph V}
variable (M : Subdivision (kleinMesh 4) G)

private theorem rim_branch_mem_iff {C : (kleinMesh 4).Subgraph} {i : Vertex 4} :
    M.branch i ∈ (M.image C).verts ↔ i ∈ C.verts := by
  refine ⟨?_, fun h => Or.inl ⟨i, h, rfl⟩⟩
  rintro (⟨j, hj, he⟩ | ⟨u, v, h, hp⟩)
  · exact M.branch.injective he ▸ hj
  · rcases M.no_inner_branch (C.adj_sub h) i hp with rfl | rfl
    · exact h.fst_mem
    · exact h.snd_mem

private theorem exterior_meets_rim_at_branch {C : (kleinMesh 4).Subgraph}
    {x : V} (hx : x ∈ ((M.restrictEdges (deleteEdges_le C.edgeSet)).image ⊤).verts)
    (hc : x ∈ (M.image C).verts) :
    ∃ i ∈ C.verts, M.branch i = x := by
  rcases hx with ⟨i, _, rfl⟩ | ⟨u,v,h,hp⟩
  · exact ⟨i, (rim_branch_mem_iff M).mp hc, rfl⟩
  rcases hc with ⟨i, hi, rfl⟩ | ⟨a,b,h',hp'⟩
  · exact ⟨i, hi, rfl⟩
  have h₀ := deleteEdges_adj.mp ((⊤ : ((kleinMesh 4).deleteEdges C.edgeSet).Subgraph).adj_sub h)
  have he : s(u,v) ≠ s(a,b) := fun e => h₀.2 (e.symm ▸ h')
  obtain ⟨i, rfl, _, hi⟩ := M.disjoint_paths h₀.1 (C.adj_sub h') he x hp hp'
  exact ⟨i, hi.elim (fun e => e.symm ▸ h'.fst_mem) (fun e => e.symm ▸ h'.snd_mem), rfl⟩

private theorem exterior_model_owning_end {C : (kleinMesh 4).Subgraph}
    (hind : ∀ a ∈ C.verts, ∀ b ∈ C.verts, (kleinMesh 4).Adj a b → C.Adj a b)
    {y : V} (hy : y ∈ (M.image ⊤).verts \ (M.image C).verts) :
    let E := M.restrictEdges (deleteEdges_le C.edgeSet)
    ∃ w ∉ C.verts, ∃ N : MinorModel ((kleinMesh 4).deleteEdges C.edgeSet) G,
      (∀ i, M.branch i ∈ N.bag i ∧ N.bag i ⊆ (E.image ⊤).verts) ∧ y ∈ N.bag w := by
  classical
  let E := M.restrictEdges (deleteEdges_le C.edgeSet)
  by_cases h : y ∈ range M.branch
  · obtain ⟨w, rfl⟩ := h
    obtain ⟨N, hN⟩ := E.exists_minorModel
    exact ⟨w, fun h => hy.2 ((rim_branch_mem_iff M).mpr h), N, hN, (hN w).1⟩
  rcases hy.1 with ⟨w, _, rfl⟩ | ⟨u,v,huv,hpath⟩
  · exact (h ⟨w, rfl⟩).elim
  have hout : ¬ C.Adj u v := fun H => hy.2 (Or.inr ⟨u, v, H, hpath⟩)
  have e : ((kleinMesh 4).deleteEdges C.edgeSet).Adj u v := deleteEdges_adj.mpr ⟨huv, hout⟩
  by_cases hu : u ∈ C.verts
  · have hv : v ∉ C.verts := fun hv => hout (hind u hu v hv huv)
    have hr : y ∈ (E.path e.symm).support := by
      change y ∈ (M.path huv.symm).support
      rwa [M.reverse huv, Walk.support_reverse, List.mem_reverse]
    obtain ⟨N, hN, hyN⟩ := E.exists_minorModel_at_end e.symm hr (fun H => h ⟨u, H.symm⟩)
    exact ⟨v, hv, N, hN, hyN⟩
  · obtain ⟨N, hN, hyN⟩ := E.exists_minorModel_at_end e hpath (fun H => h ⟨v, H.symm⟩)
    exact ⟨u, hu, N, hN, hyN⟩

private theorem nonadjacent_triangle_root {C : (kleinMesh 4).Subgraph}
    (hC : C ∈ TriangularDisks (kleinMesh 4)) {w : Vertex 4} (hw : w ∉ C.verts) :
    ∃ u ∈ C.verts, ¬ (kleinMesh 4).Adj u w := by
  by_contra! h
  have hcl : (kleinMesh 4).IsClique (insert w C.verts) := by
    rintro x (rfl | hx) y (rfl | hy) hxy
    · exact (hxy rfl).elim
    · exact (h y hy).symm
    · exact h x hx
    · exact hC.2.2 hx hy hxy
  obtain ⟨C', hC', hle, _⟩ := clique_in_triangular_disk le_rfl _ hcl
  have hcard := Set.ncard_le_ncard hle
  rw [Set.ncard_insert_of_notMem hw, hC.2.1, hC'.2.1] at hcard
  omega

/-- A rooted complete minor in a facial patch, together with an escape
from its fourth bag, yields a jump minor of the fixed mesh. -/
theorem fixed_mesh_K7_of_rooted_rim_model {C : (kleinMesh 4).Subgraph}
    (hC : C ∈ TriangularDisks (kleinMesh 4)) {K : G.Subgraph}
    (hkiss : (M.image ⊤).verts ∩ K.verts ⊆ (M.image C).verts)
    (L : MinorModel (⊤ : SimpleGraph (Option C.verts)) G)
    (hLK : ∀ i, L.bag i ⊆ K.verts)
    (hroots : ∀ i : C.verts, M.branch i.val ∈ L.bag (some i))
    {d y : V} (hd : d ∈ L.bag none) (hy : y ∈ (M.image ⊤).verts \ (M.image C).verts)
    (p : G.Walk d y)
    (hboundary : ∀ x ∈ p.support, x ∈ K.verts ∨ x ∈ (M.image ⊤).verts → x = d ∨ x = y) :
    HasK7Minor G := by
  classical
  let F := kleinMesh 4
  let E := M.restrictEdges (deleteEdges_le C.edgeSet)
  have hInd a (ha : a ∈ C.verts) b (hb : b ∈ C.verts) (hab : F.Adj a b) : C.Adj a b :=
    hC.1.symm ▸ (show (inducedSubgraph F C.verts).Adj a b from ⟨ha, hb, hab⟩)
  obtain ⟨w, hw, N, hN, hyN⟩ := exterior_model_owning_end M hInd hy
  obtain ⟨u, hu, hnon⟩ := nonadjacent_triangle_root hC hw
  let R (i : Vertex 4) : Set V := if h : i ∈ C.verts then L.bag (some ⟨i,h⟩) else ∅
  let A (i : Vertex 4) : Set V := if i = u then R i ∪ L.bag none else R i
  have hR {i : Vertex 4} (hi : i ∈ C.verts) : R i = L.bag (some ⟨i, hi⟩) := dite_eq_left hi
  have hRle (i : Vertex 4) : R i ⊆ A i := by
    by_cases e : i = u <;> simp [A, e, subset_union_left]
  have hRdisj : Pairwise (fun i j => Disjoint (R i) (R j)) := by
    intro i j h
    by_cases hi : i ∈ C.verts <;> by_cases hj : j ∈ C.verts <;> simp only [R, hi, hj, dite_true,
      dite_false, empty_disjoint, disjoint_empty]
    exact L.disjoint (fun he => h (congrArg Subtype.val (Option.some.inj he)))
  have hnone (i : Vertex 4) : Disjoint (L.bag none) (R i) := by
    by_cases hi : i ∈ C.verts
    · rw [hR hi]
      exact L.disjoint (by simp)
    · simp [R, hi]
  have hAdisj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j h
    by_cases hi : i = u
    · subst i
      simpa only [A, ite_true, ite_false, h.symm, disjoint_union_left] using
        And.intro (hRdisj h) (hnone j)
    · by_cases hj : j = u
      · subst j
        simpa only [A, hi, ite_true, ite_false, disjoint_union_right] using
          And.intro (hRdisj h) (hnone i).symm
      · simpa only [A, hi, hj, ite_false] using hRdisj h
  have hAK i : A i ⊆ K.verts := by
    have hr : R i ⊆ K.verts := by
      by_cases hi : i ∈ C.verts
      · rw [hR hi]
        exact hLK _
      · simp [R, hi]
    by_cases he : i = u
    · simpa [A, he, union_subset_iff] using And.intro hr (hLK none)
    · simpa [A, he] using hr
  have hAroot {i : Vertex 4} (hi : i ∈ C.verts) : M.branch i ∈ A i :=
    hRle i (hR hi ▸ hroots ⟨i, hi⟩)
  have hAconn {i : Vertex 4} (hi : i ∈ C.verts) : (G.induce (A i)).Connected := by
    by_cases he : i = u
    · have hc := L.contact (show (⊤ : SimpleGraph (Option C.verts)).Adj (some ⟨i, hi⟩) none
        from by simp)
      rw [show A i = L.bag (some ⟨i, hi⟩) ∪ L.bag none by simp only [A, he, ite_true, hR hu]]
      subst i
      obtain ⟨a, ha, b, hb, h⟩ := hc
      exact connected_induce_union (L.connected _).preconnected (L.connected _).preconnected ha hb h
    · rw [show A i = R i from ite_eq_right he, hR hi]
      exact L.connected (some ⟨i, hi⟩)
  have hbaseK {i : Vertex 4} {x : V} (hx : x ∈ N.bag i) (hk : x ∈ K.verts) :
      x = M.branch i ∧ i ∈ C.verts := by
    have hxE := (hN i).2 hx
    have hxM : x ∈ (M.image ⊤).verts := by
      rcases hxE with ⟨j, _, rfl⟩ | ⟨a,b,h,hx⟩
      · exact Or.inl ⟨j, trivial, rfl⟩
      · exact Or.inr ⟨a,b,(deleteEdges_le C.edgeSet) h,hx⟩
    obtain ⟨j, hj, rfl⟩ := exterior_meets_rim_at_branch M hxE (hkiss ⟨hxM,hk⟩)
    have he : i = j := by
      by_contra h
      exact Set.disjoint_left.mp (N.disjoint h) hx (hN j).1
    exact ⟨congrArg M.branch he.symm, he.symm ▸ hj⟩
  have hNA {i j : Vertex 4} (hij : i ≠ j) : Disjoint (N.bag i) (A j) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨rfl, hi⟩ := hbaseK hx (hAK j hx')
    exact Set.disjoint_left.mp (hAdisj hij) (hAroot hi) hx'
  let Q : MinorModel F G := {
    bag := fun i => N.bag i ∪ A i
    connected := by
      intro i
      by_cases hi : i ∈ C.verts
      · exact induce_union_connected (N.connected i).preconnected (hAconn hi).preconnected
          ⟨M.branch i, (hN i).1, hAroot hi⟩
      · have he : i ≠ u := fun h => hi (h.symm ▸ hu)
        rw [show A i = R i from ite_eq_right he, show R i = ∅ from dite_eq_right hi, union_empty]
        exact N.connected i
    disjoint := by
      intro i j hij
      exact ((N.disjoint hij).union_right (hNA hij)).union_left
        ((hNA hij.symm).symm.union_right (hAdisj hij))
    contact := by
      intro i j hij
      by_cases h : C.Adj i j
      · have hl : (⊤ : SimpleGraph (Option C.verts)).Adj (some ⟨i, h.fst_mem⟩)
            (some ⟨j, h.snd_mem⟩) := fun he => hij.ne (congrArg Subtype.val (Option.some.inj he))
        obtain ⟨a, ha, b, hb, hab⟩ := L.contact hl
        exact ⟨a, Or.inr (hRle i (hR h.fst_mem ▸ ha)),
          b, Or.inr (hRle j (hR h.snd_mem ▸ hb)), hab⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := N.contact (deleteEdges_adj.mpr ⟨hij, h⟩)
        exact ⟨a, Or.inl ha, b, Or.inl hb, hab⟩ }
  have hdy : d ≠ y := fun he => hy.2 (hkiss ⟨hy.1, he ▸ hLK none hd⟩)
  have hdQ : d ∈ Q.bag u := Or.inr (by simpa [A] using
    (Or.inr hd : d ∈ R u ∪ L.bag none))
  have hyQ : y ∈ Q.bag w := Or.inl hyN
  have huv : u ≠ w := fun he => hw (he ▸ hu)
  let r := p.bypass
  have hr := Walk.not_nil_of_ne (p := r) hdy
  have hconcat := r.support_dropLast_concat hr
  have hnd := p.bypass_isPath.support_nodup
  change r.support.Nodup at hnd
  rw [← hconcat, List.nodup_append'] at hnd
  have havoid i (hi : i ≠ u) : Disjoint {x | x ∈ r.dropLast.support} (Q.bag i) := by
    rw [Set.disjoint_left]
    intro x hx hxQ
    have hxR : x ∈ r.support := by rw [← hconcat]; exact List.mem_append_left _ hx
    have hxFull : x ∈ K.verts ∨ x ∈ (M.image ⊤).verts := by
      rcases hxQ with h | h
      · right
        rcases (hN i).2 h with ⟨j, _, rfl⟩ | ⟨a, b, h, hp⟩
        · exact Or.inl ⟨j, trivial, rfl⟩
        · exact Or.inr ⟨a, b, (deleteEdges_le C.edgeSet) h, hp⟩
      · exact Or.inl (hAK i h)
    rcases hboundary x (p.support_bypass_subset_support hxR) hxFull with he | he
    · exact Set.disjoint_left.mp (Q.disjoint hi) (he ▸ hxQ) hdQ
    · exact hnd.2.2 (he ▸ hx) (List.mem_singleton_self y)
  obtain ⟨Q', _⟩ := exists_minorModel_addEdgeAlong Q hdQ hyQ hdy r havoid
  have hnc : ¬ Confluent (TriangularDisks F) u w := fun ⟨_, hC', h₁, h₂⟩ =>
    hnon (hC'.2.2 h₁ h₂ huv)
  obtain ⟨P⟩ := fixed_mesh_enlargement_hasK7Minor (.jump u w huv hnc)
  exact ⟨P.comp Q'⟩

end Paper2.Surfaces.KleinSquareMesh
