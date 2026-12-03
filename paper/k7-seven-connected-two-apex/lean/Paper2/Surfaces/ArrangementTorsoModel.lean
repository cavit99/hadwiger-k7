module

public import Paper2.Surfaces.ArrangementTorso

/-! The linked-cell torso is a minor with the original society labels
in their corresponding branch sets. -/

@[expose] public section

namespace Paper2.Surfaces.ApexSegregation

open GraphMinor SimpleGraph Set

variable {V I : Type} {G : SimpleGraph V} {A : Set V}
  (S : ApexSegregation G A I) (ordinary : Set I)

/-- Rooted clique models in the ordinary cells combine into a rooted
model of the torso. The vertices of the nonordinary societies stay in
their original branches, so their edges give direct contacts. -/
theorem exists_rooted_torso_minor
    (hLinked : ∀ i ∈ ordinary,
      ∃ M : MinorModel (⊤ : SimpleGraph (S.boundary i)) (S.society i).coe,
        ∀ x : S.boundary i, (⟨x.val,S.boundary_subset i x.property⟩ :
          (S.society i).verts) ∈ M.bag x) :
    ∃ M : MinorModel (S.torso ordinary) G, ∀ x, x.val ∈ M.bag x := by
  classical
  choose model hRoot using hLinked
  let W := S.torsoVertices ordinary
  let localBag (i : I) (hi : i ∈ ordinary) (x : S.boundary i) : Set V :=
    Subtype.val '' (model i hi).bag x
  let bag (x : W) : Set V := {x.val} ∪ ⋃ i : {i // i ∈ ordinary ∧ x.val ∈ S.boundary i},
    localBag i.val i.property.1 ⟨x.val,i.property.2⟩
  have hRootIn (x : W) : x.val ∈ bag x := Or.inl (mem_singleton _)
  have hLocalIn {x : W} {i : I} (hi : i ∈ ordinary) (hx : x.val ∈ S.boundary i) :
      localBag i hi ⟨x.val,hx⟩ ⊆ bag x :=
    fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨i,hi,hx⟩,h⟩)
  have hCell {i : I} (hi : i ∈ ordinary) (x : S.boundary i) :
      localBag i hi x ⊆ (S.society i).verts := by
    rintro _ ⟨v,_,rfl⟩
    exact v.property
  have hRootOnly {i : I} (hi : i ∈ ordinary) (u : S.boundary i) {x : V}
      (hx : x ∈ localBag i hi u) (hW : x ∈ W) : x = u.val := by
    obtain ⟨v,hv,rfl⟩ := hx
    let root : S.boundary i := ⟨v.val,S.ordinary_torso_vertex_mem_boundary ordinary hi v.property hW⟩
    have hV : v ∈ (model i hi).bag root := hRoot i hi root
    by_contra hne
    exact Set.disjoint_left.mp ((model i hi).disjoint (fun h => hne (congrArg Subtype.val h)))
      hV hv
  have hBagRootOnly (u : W) {x : V} (hx : x ∈ bag u) (hW : x ∈ W) : x = u.val := by
    rcases hx with hx | hx
    · exact mem_singleton_iff.mp hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hRootOnly i.property.1 ⟨u.val,i.property.2⟩ hi hW
  have hDisjoint : Pairwise fun u v : W => Disjoint (bag u) (bag v) := by
    intro u v hne
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    by_cases hW : x ∈ W
    · exact hne (Subtype.ext ((hBagRootOnly u hx hW).symm.trans (hBagRootOnly v hy hW)))
    rcases hx with hx | hx
    · exact hW ((mem_singleton_iff.mp hx).symm ▸ u.property)
    rcases hy with hy | hy
    · exact hW ((mem_singleton_iff.mp hy).symm ▸ v.property)
    obtain ⟨⟨i,hi,hiu⟩,hxi⟩ := mem_iUnion.mp hx
    obtain ⟨⟨j,hj,hjv⟩,hxj⟩ := mem_iUnion.mp hy
    have hij : i = j := by
      by_contra h
      exact hW (S.boundary_subset_torsoVertices ordinary i
        (S.shared h ⟨hCell hi ⟨u.val,hiu⟩ hxi,hCell hj ⟨v.val,hjv⟩ hxj⟩))
    subst j
    obtain ⟨a,ha,rfl⟩ := hxi
    obtain ⟨b,hb,hab⟩ := hxj
    have he : b = a := Subtype.ext hab
    have hne' : (⟨u.val,hiu⟩ : S.boundary i) ≠ ⟨v.val,hjv⟩ :=
      fun h => hne (Subtype.ext (congrArg (fun w : S.boundary i => w.val) h))
    exact Set.disjoint_left.mp ((model i hi).disjoint hne') ha (he ▸ hb)
  have hConnected (u : W) : (G.induce (bag u)).Connected := by
    let v : bag u := ⟨u.val,hRootIn u⟩
    let _ : Nonempty (bag u) := ⟨v⟩
    have hReach (x : bag u) : (G.induce (bag u)).Reachable x v := by
      rcases x.property with hx | hx
      · have h : x = v := Subtype.ext (mem_singleton_iff.mp hx)
        rw [h]
      · obtain ⟨⟨i,hi,hu⟩,hxi⟩ := mem_iUnion.mp hx
        obtain ⟨a,ha,hax⟩ := hxi
        let root : S.boundary i := ⟨u.val,hu⟩
        let b : (S.society i).verts := ⟨u.val,S.boundary_subset i hu⟩
        let F : (S.society i).coe.induce ((model i hi).bag root) →g G.induce (bag u) :=
          ⟨fun w => ⟨w.val.val,hLocalIn hi hu ⟨w.val,w.property,rfl⟩⟩,
            fun {x y} h => (S.society i).adj_sub h⟩
        obtain ⟨p⟩ := ((model i hi).connected root).preconnected ⟨a,ha⟩ ⟨b,hRoot i hi root⟩
        have hFirst : F ⟨a,ha⟩ = x := Subtype.ext hax
        have hLast : F ⟨b,hRoot i hi root⟩ = v := rfl
        have p' := p.map F
        rw [hFirst,hLast] at p'
        exact ⟨p'⟩
    exact ⟨fun x y => (hReach x).trans (hReach y).symm⟩
  refine ⟨{ bag := bag, connected := hConnected, disjoint := hDisjoint, contact := ?_ },hRootIn⟩
  intro u v huv
  have hContact (x y : W) (hne : x ≠ y)
      (h : (∃ i ∈ ordinary, x.val ∈ S.boundary i ∧ y.val ∈ S.boundary i) ∨
        ∃ i ∉ ordinary, (S.society i).Adj x.val y.val) :
      ∃ a ∈ bag x, ∃ b ∈ bag y, G.Adj a b := by
    rcases h with ⟨i,hi,hx,hy⟩ | ⟨i,_,hxy⟩
    · let x' : S.boundary i := ⟨x.val,hx⟩
      let y' : S.boundary i := ⟨y.val,hy⟩
      have hxy : (⊤ : SimpleGraph (S.boundary i)).Adj x' y' :=
        fun h => hne (Subtype.ext (congrArg (fun w : S.boundary i => w.val) h))
      obtain ⟨a,ha,b,hb,hab⟩ := (model i hi).contact hxy
      exact ⟨a.val,hLocalIn hi hx ⟨a,ha,rfl⟩,b.val,hLocalIn hi hy ⟨b,hb,rfl⟩,
        (S.society i).adj_sub hab⟩
    · exact ⟨x.val,hRootIn x,y.val,hRootIn y,(S.society i).adj_sub hxy⟩
  rcases huv.2 with h | h
  · exact hContact u v huv.1 h
  · obtain ⟨a,ha,b,hb,hab⟩ := hContact v u huv.1.symm h
    exact ⟨b,hb,a,ha,hab.symm⟩

end Paper2.Surfaces.ApexSegregation
