import C21.HelperReductions

/-! Passing from a side in an arbitrary host to its induced rooted graph. -/

namespace C21.Graph.HelperReductions

open RootedSeparation BilightGlobal

variable {G : Graph} {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)}

theorem closedMinimum (min : Minimal G r A) :
    ∃ (H : Graph) (s : Fin 5 ↪ Fin H.n) (B : Finset (Fin H.n)),
      Minimal H s B ∧ B = (rootSet s)ᶜ := by
  classical
  let U := A ∪ rootSet r
  let H := restriction G U
  let f (i : Fin H.n) : Fin G.n := (label U i).val
  have inj : Function.Injective f := Subtype.val_injective.comp (label U).injective
  have sur (x) (hx : x ∈ U) : ∃ j, f j = x := by
    obtain ⟨j,hj⟩ := (label U).surjective ⟨x,hx⟩
    exact ⟨j,congrArg Subtype.val hj⟩
  have root (i) : r i ∈ rootSet r := (mem_roots r _).mpr ⟨i,rfl⟩
  choose g hg using (fun i => sur _ (Finset.mem_union_right A (root i)))
  let s : Fin 5 ↪ Fin H.n := ⟨g, fun i j eq => r.injective ((hg i).symm.trans ((congrArg f eq).trans (hg j)))⟩
  have fs (i) : f (s i) = r i := hg i
  have roots (j) : j ∈ rootSet s ↔ f j ∈ rootSet r := by
    simp only [mem_roots]
    exact ⟨fun ⟨i,e⟩ => ⟨i,fs i ▸ congrArg f e⟩,
      fun ⟨i,e⟩ => ⟨i,inj ((fs i).trans e)⟩⟩
  let B := (rootSet s)ᶜ
  have inside (j) : j ∈ B ↔ f j ∈ A := by
    have cover : f j ∈ A ∨ f j ∈ rootSet r := Finset.mem_union.mp (label U j).property
    have apart : f j ∈ A → f j ∉ rootSet r := fun h => Finset.disjoint_left.mp min.1.1.disjoint h
    simp only [B,Finset.mem_compl,roots]
    tauto
  have imageB : B.image f = A := by
    ext x
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (inside i).mp hi
    · intro hx
      obtain ⟨i,rfl⟩ := sur x (Finset.mem_union_left _ hx)
      exact Finset.mem_image.mpr ⟨i,(inside i).mpr hx,rfl⟩
  have imageSize (Z : Finset (Fin H.n)) : (Z.image f).card = Z.card :=
    Finset.card_image_of_injective _ inj
  have size : B.card = A.card := imageSize B ▸ congrArg Finset.card imageB
  have agree (Z : Finset (Fin H.n)) (sub : Z ⊆ B) :
      G.boundary (Z.image f) = (H.boundary Z).image f ∧ density G (Z.image f) = density H Z := by
    have nei {i : Fin H.n} (hi : i ∈ Z) {w} (e : G.graph.Adj (f i) w) : w ∈ U := by
      by_cases h : w ∈ A
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (min.1.1.boundary ((mem_vertexBoundary _ _ _).mpr
          ⟨h,f i,(inside _).mp (sub hi),e⟩))
    constructor
    · ext x
      constructor
      · intro hx
        obtain ⟨out,t,ht,tx⟩ := (mem_vertexBoundary _ _ _).mp hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨j,rfl⟩ := sur x (nei hi tx)
        exact Finset.mem_image.mpr ⟨j,(mem_vertexBoundary _ _ _).mpr
          ⟨fun h => out (Finset.mem_image_of_mem _ h),i,hi,tx⟩,rfl⟩
      · intro hx
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨out,i,hi,ij⟩ := (mem_vertexBoundary _ _ _).mp hj
        exact (mem_vertexBoundary _ _ _).mpr ⟨by
          intro h
          obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp h
          exact out (inj eq ▸ ht),
          f i,Finset.mem_image_of_mem _ hi,ij⟩
    · have eq : incidentEdges G.graph (Z.image f) = (incidentEdges H.graph Z).image (Sym2.map f) := by
        ext e
        induction e using Sym2.inductionOn with
        | _ x y =>
          constructor
          · intro h
            obtain ⟨adj,v,hv,ends⟩ := (mem_incidentEdges _ _ _).mp h
            obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
            rcases Sym2.mem_iff.mp ends with rfl | rfl
            · obtain ⟨j,rfl⟩ := sur y (nei hi adj)
              exact Finset.mem_image.mpr ⟨s(i,j),(mem_incidentEdges _ _ _).mpr
                ⟨adj,i,hi,Sym2.mem_mk_left _ _⟩,rfl⟩
            · obtain ⟨j,rfl⟩ := sur x (nei hi (show G.graph.Adj x (f i) from adj).symm)
              exact Finset.mem_image.mpr ⟨s(j,i),(mem_incidentEdges _ _ _).mpr
                ⟨adj,i,hi,Sym2.mem_mk_right _ _⟩,rfl⟩
          · intro h
            obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp h
            rw [← eq]
            induction t using Sym2.inductionOn with
            | _ i j =>
              obtain ⟨e,v,hv,hit⟩ := (mem_incidentEdges _ _ _).mp ht
              exact (mem_incidentEdges _ _ _).mpr
                ⟨e,f v,Finset.mem_image_of_mem _ hv,Sym2.mem_map.mpr ⟨v,hit,rfl⟩⟩
      have inc : G.incident (Z.image f) = H.incident Z := by
        change (incidentEdges _ _).card = (incidentEdges _ _).card
        rw [eq,Finset.card_image_of_injective _ (Sym2.map.injective inj)]
      simp only [density,inc,imageSize]
  have side : Side H s B := ⟨Finset.disjoint_left.mpr fun _ h q => Finset.mem_compl.mp h q,
    fun _ h => by simpa [B] using ((mem_vertexBoundary _ _ _).mp h).1⟩
  have light : Light H B := by
    intro Z sub small
    obtain ⟨b,d⟩ := agree Z sub
    rw [← d]
    apply min.1.2.1 _ (imageB ▸ Finset.image_subset_image sub)
    rwa [b,imageSize]
  have den := (agree B (fun _ h => h)).2
  rw [imageB] at den
  let M : SideMinor H s B G r A := {
    toModel := Model.ofInjectiveHom f inj (fun h => h)
    roots := fun i => (fs i).symm
    supported := by
      rintro j (h|h) x rfl
      · exact .inl ((inside _).mp h)
      · exact .inr ((roots _).mp h) }
  have bad : Bad H s B := ⟨side,light,den ▸ min.1.2.2.1,fun h => min.1.2.2.2 (M.lift h)⟩
  have count := restriction_count (G := G) Uᶜ
  rw [compl_compl] at count
  have ed : H.edges ≤ G.edges := Nat.le.intro count
  refine ⟨H,s,B,⟨bad,?_⟩,rfl⟩
  intro J t C smaller
  apply min.2 J t C
  rcases smaller with h|⟨eq,h⟩
  · exact .inl (size ▸ h)
  · exact .inr ⟨eq.trans size,h.trans_le ed⟩

end C21.Graph.HelperReductions
