module

public import Paper2.ExtHT2018.FaceEscape
public import Paper2.ExtHT2018.KleinPatches

/-! Escaping from a crossed disk patch while retaining its crossing. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set GraphMinor

variable {V : Type} {G : SimpleGraph V}

/-- A crossed list contains at least four vertices. -/
theorem crossing_length_ge_four {K : SimpleGraph V} {T : List V}
    (h : HP25.IsCrossed K T) : 4 ≤ T.length := by
  obtain ⟨_, _, _, _, _, _, ⟨i, r, j, s, hir, hrj, hjs, _, _, _, hs⟩, _⟩ := h
  have h₄ := (List.getElem?_eq_some_iff.mp hs).1
  omega

/-- Four feet on a four-vertex rim occupy all positions in their crossing order. -/
theorem crossing_order_of_length_four {T : List V} {a b c d : V} (hlen : T.length = 4)
    (hcross : ∃ i r j s : ℕ, i < r ∧ r < j ∧ j < s ∧
      T[i]? = some a ∧ T[r]? = some c ∧ T[j]? = some b ∧ T[s]? = some d) :
    T = [a, c, b, d] := by
  obtain ⟨i, r, j, s, hir, hrj, hjs, hi, hr, hj, hs⟩ := hcross
  have hlast := (List.getElem?_eq_some_iff.mp hs).1
  apply List.ext_getElem?
  intro k
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with
    h | h | h | h | h
  · subst k
    change T[0]? = some a
    rwa [show 0 = i by omega]
  · subst k
    change T[1]? = some c
    rwa [show 1 = r by omega]
  · subst k
    change T[2]? = some b
    rwa [show 2 = j by omega]
  · subst k
    change T[3]? = some d
    rwa [show 3 = s by omega]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using h)]

private theorem crossed_four_vertex_patch_dense (K : G.Subgraph) [Finite V]
    {T : List V} (hT : HP25.IsCycleList K.spanningCoe T) (hv : ∀ x ∈ T, x ∈ K.verts)
    (hcross : HP25.IsCrossed K.spanningCoe T) (hsize : K.verts.ncard ≤ 4) :
    5 ≤ edgeCount (G.induce K.verts) := by
  classical
  have hcard : ({x | x ∈ T} : Set V).ncard = T.length := by
    have he : ({x | x ∈ T} : Set V) = (T.toFinset : Set V) := by ext; simp
    rw [he, ncard_coe_finset, List.toFinset_card_of_nodup hT.2.1]
  have hle := Set.ncard_le_ncard (show {x | x ∈ T} ⊆ K.verts from fun x hx => hv x hx)
  have hlen : T.length = 4 := by
    have := crossing_length_ge_four hcross
    omega
  have hverts : {x | x ∈ T} = K.verts :=
    Set.eq_of_subset_of_ncard_le (fun x hx => hv x hx) (by rw [hcard, hlen]; exact hsize)
  obtain ⟨a, b, c, d, p, q, ⟨i, r, j, s, hir, hrj, hjs, hi, hr, hj, hs⟩, hp, hq, _⟩ := hcross
  have hT' := crossing_order_of_length_four hlen ⟨i, r, j, s, hir, hrj, hjs, hi, hr, hj, hs⟩
  subst T
  have ac : K.Adj a c := hT.2.2 (a, c) (by simp [List.rotate])
  have cb : K.Adj c b := hT.2.2 (c, b) (by simp [List.rotate])
  have bd : K.Adj b d := hT.2.2 (b, d) (by simp [List.rotate])
  have da : K.Adj d a := hT.2.2 (d, a) (by simp [List.rotate])
  have hx {u v : V} (w : K.spanningCoe.Walk u v)
      (hw : HP25.IsTPath K.spanningCoe [a, c, b, d] w) (huv : u ≠ v) : K.Adj u v := by
    have hnil : ¬ w.Nil := Walk.not_nil_of_ne huv
    have hu : K.Adj u w.snd := w.adj_snd hnil
    by_cases he : w.snd = v
    · exact he ▸ hu
    · have hs : w.snd ∈ ({x | x ∈ [a, c, b, d]} : Set V) := hverts.symm ▸ hu.snd_mem
      exact (hw.2.2.2 _ (List.mem_of_mem_tail (w.snd_mem_tail_support hnil)) hu.ne.symm he).1 hs |>.elim
  have hnd : ([a,c,b,d] : List V).Nodup := hT.2.1
  have ab := hx p hp ((List.pairwise_cons.mp hnd).1 b (by simp))
  have cd := hx q hq ((List.pairwise_cons.mp hnd.tail).1 d (by simp))
  let f : Fin 4 → K.verts := fun i => ⟨[a, c, b, d].get i, hv _ (List.get_mem _ _)⟩
  have hf : Function.Injective f := by
    intro i j he
    have he' := congrArg (fun x : K.verts => x.val) he
    exact (hnd.get_inj_iff).mp he'
  let e : clique 4 ↪g G.induce K.verts :=
    ⟨⟨f, hf⟩, by
      intro i j
      constructor
      · intro h
        exact fun he => h.ne (congrArg f he)
      · intro h
        change i ≠ j at h
        change G.Adj (f i).val (f j).val
        fin_cases i <;> fin_cases j <;> first
          | exact (h rfl).elim
          | exact K.adj_sub ac | exact K.adj_sub ac.symm
          | exact K.adj_sub cb | exact K.adj_sub cb.symm
          | exact K.adj_sub bd | exact K.adj_sub bd.symm
          | exact K.adj_sub da | exact K.adj_sub da.symm
          | exact K.adj_sub ab | exact K.adj_sub ab.symm
          | exact K.adj_sub cd | exact K.adj_sub cd.symm⟩
  have hcount : 5 ≤ edgeCount (clique 4) := by
    change 5 ≤ (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard
    simpa only [edgeFinset, ← Set.ncard_eq_toFinset_card'] using
      (show 5 ≤ ((⊤ : SimpleGraph (Fin 4)).edgeFinset).card by
        rw [card_edgeFinset_top_eq_card_choose_two]
        decide)
  exact hcount.trans (Nat.card_le_card_of_injective e.mapEdgeSet e.mapEdgeSet.injective)

/-- A crossed patch has an escape past any three vertices to a disjoint
set of at least two vertices. When the patch owns all edges at its
interior, the escape starts on its boundary. -/
theorem exists_escape_from_crossed_patch [Finite V] (hG : WeaklyFourConnected G)
    {K C : G.Subgraph} (hCK : C ≤ K)
    (hown : ∀ x ∈ K.verts \ C.verts, ∀ y, G.Adj x y → K.Adj x y)
    {T : List V} (hT : HP25.IsCycleList K.spanningCoe T) (hv : ∀ x ∈ T, x ∈ K.verts)
    (hcross : HP25.IsCrossed K.spanningCoe T)
    {X B : Set V} (hXC : X ⊆ C.verts) (hd : Disjoint K.verts B)
    (hsize : X.ncard ≤ 3) (hB : 1 < B.ncard) :
    ∃ (a : V) (b : V), a ∈ C.verts \ X ∧ b ∈ B ∧
      ∃ p : G.Walk a b, p.IsPath ∧
        (∀ z ∈ p.support, z ∉ X) ∧
        (∀ z ∈ p.support, z ∈ K.verts → z = a) ∧
        ∀ z ∈ p.support, z ∈ B → z = b := by
  have hsmall : 5 ≤ edgeCount (G.induce K.verts) ∨ 1 < (K.verts \ X).ncard := by
    by_cases hK : K.verts.ncard ≤ 4
    · exact Or.inl (crossed_four_vertex_patch_dense K hT hv hcross hK)
    · have he := Set.ncard_sdiff_add_ncard_of_subset (hXC.trans hCK.1)
      exact Or.inr (by omega)
  obtain ⟨a, b, ha, hb, p, hp, hX, hK, hB'⟩ :=
    hG.exists_escape (hXC.trans hCK.1) hd hsize hB hsmall
  have hab : a ≠ b := fun he => Set.disjoint_left.mp hd ha.1 (he.symm ▸ hb)
  have hC : a ∈ C.verts := by
    by_contra hn
    have h := p.adj_snd (Walk.not_nil_of_ne hab)
    have hh := hown a ⟨ha.1, hn⟩ _ h
    exact h.ne.symm (hK _ (List.mem_of_mem_tail (p.snd_mem_tail_support (Walk.not_nil_of_ne hab)))
      hh.snd_mem)
  exact ⟨a, b, ⟨hC, ha.2⟩, hb, p, hp, hX, hK, hB'⟩

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas GraphMinor

/-- A crossed facial patch has an escape from a nonbranch vertex of its
boundary to the subdivision off the face. The escape meets the patch only
at its starting vertex and the rest of the subdivision only at its endpoint. -/
theorem fixed_mesh_face_cross_with_escape {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : WeaklyFourConnected G) (M : Subdivision (kleinMesh 4) G)
    (hfree : ¬ HasK7Minor G)
    (hnot : ¬ HasLocallyPlanarExtension (TriangularDisks (kleinMesh 4)) G) :
    ∃ assign : {B : G.Subgraph // IsBridge (M.image ⊤) B} → G.Subgraph,
      (∀ B, assign B ∈ M.image '' TriangularDisks (kleinMesh 4) ∧
        B.val.verts ∩ (M.image ⊤).verts ⊆ (assign B).verts) ∧
      ∃ C ∈ TriangularDisks (kleinMesh 4), ∃ T : List V,
        {x | x ∈ T} = (M.image C).verts ∧
        (∀ u v, (M.image C).Adj u v ↔ ∃ e ∈ T.zip (T.rotate 1), s(e.1, e.2) = s(u, v)) ∧
        HP25.IsCycleList (bridgePatch assign (M.image C)).spanningCoe T ∧
        HP25.IsCrossed (bridgePatch assign (M.image C)).spanningCoe T ∧
        ∃ (a : V) (b : V), a ∈ (M.image C).verts ∧ a ∉ Set.range M.branch ∧
          b ∈ (M.image ⊤).verts \ (M.image C).verts ∧
          ∃ p : G.Walk a b, p.IsPath ∧
            (∀ x ∈ p.support, x ∈ (bridgePatch assign (M.image C)).verts → x = a) ∧
            ∀ x ∈ p.support, x ∈ (M.image ⊤).verts → x = a ∨ x = b := by
  obtain ⟨assign, hAssign, _, ⟨C, hC, rfl⟩, T, hT, hE, hcyc, hcross⟩ :=
    fixed_mesh_face_cross hG M hfree hnot
  refine ⟨assign, hAssign, C, hC, T, hT, hE, hcyc, hcross, ?_⟩
  have hCK : M.image C ≤ bridgePatch assign (M.image C) := le_sup_left
  have hOutside := outside_bridgePatch (C := M.image C) assign (fun B => (hAssign B).2)
  have hDisjoint := Set.disjoint_left.mpr (fun _ hx hy => hOutside hy hx)
  have hRoot : M.branch '' C.verts ⊆ (M.image C).verts := Set.subset_union_left
  have hRootSize : (M.branch '' C.verts).ncard ≤ 3 := by
    rw [Set.ncard_image_of_injective _ M.branch.injective, hC.2.1]
  have hv x (hx : x ∈ T) : x ∈ (bridgePatch assign (M.image C)).verts :=
    hCK.1 (hT ▸ hx)
  obtain ⟨a, b, ha, hb, p, hp, _, hpK, hpB⟩ :=
    exists_escape_from_crossed_patch hG hCK
      (fun _ hx _ h => bridgePatch_owns_interior assign (fun B => (hAssign B).2) hx h)
      hcyc hv hcross hRoot hDisjoint hRootSize (fixed_mesh_face_outside M hC)
  refine ⟨a, b, ha.1, ?_, hb, p, hp, hpK, ?_⟩
  · rintro ⟨x, rfl⟩
    apply ha.2
    refine ⟨x, ?_, rfl⟩
    rcases ha.1 with ⟨y, hy, he⟩ | ⟨u, v, h, hx⟩
    · exact M.branch.injective he ▸ hy
    · rcases M.no_inner_branch (C.adj_sub h) x hx with rfl | rfl
      · exact h.fst_mem
      · exact h.snd_mem
  · intro x hx h
    by_cases hxC : x ∈ (M.image C).verts
    · exact Or.inl (hpK x hx (hCK.1 hxC))
    · exact Or.inr (hpB x hx ⟨h, hxC⟩)

end Paper2.Surfaces.KleinSquareMesh
