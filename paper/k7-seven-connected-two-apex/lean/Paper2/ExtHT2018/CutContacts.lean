module

public import Paper2.ExtHT2018.FibreCut
public import Paper2.ExtHT2018.TreeCut

/-! Both sides of a tree-fibre edge have enough contacts for an original
vertex split when the expanded graph has minimum degree three. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {H : SimpleGraph V}

theorem Split.minDegree_three {v : U} [Finite U] (S : Split F v) (hF : MinDegree F 3) :
    MinDegree S.graph 3 := by
  classical
  intro x
  change 3 ≤ (S.graph.neighborSet x).ncard
  cases x with
  | none =>
    have hinj : Function.Injective (some : U → Option U) := Option.some_injective _
    have hle : insert (some v) (some '' (F.neighborSet v \ S.first)) ⊆ S.graph.neighborSet none := by
      rintro _ (rfl | ⟨y,hy,rfl⟩)
      · exact S.first_mate_adj.symm
      · exact S.second_edge hy.1 hy.2
    have hnot : some v ∉ some '' (F.neighborSet v \ S.first) := by
      rintro ⟨y,hy,he⟩
      have h := Option.some.inj he
      subst y
      exact F.irrefl hy.1
    have h := Set.ncard_le_ncard hle
    rw [Set.ncard_insert_of_notMem hnot,Set.ncard_image_of_injective _ hinj] at h
    have := S.second_size
    omega
  | some a =>
    by_cases h : a = v
    · subst a
      have hinj : Function.Injective (some : U → Option U) := Option.some_injective _
      have hle : insert none (some '' S.first) ⊆ S.graph.neighborSet (some v) := by
        rintro _ (rfl | ⟨y,hy,rfl⟩)
        · exact S.first_mate_adj
        · exact S.first_edge hy
      have hnot : none ∉ some '' S.first := by
        rintro ⟨y,_,he⟩
        exact Option.some_ne_none y he
      have hn := Set.ncard_le_ncard hle
      rw [Set.ncard_insert_of_notMem hnot,Set.ncard_image_of_injective _ hinj] at hn
      have := S.first_size
      omega
    · let f (b : U) := S.endpoint b a
      have hf : Function.Injective f := by
        intro b c he
        exact (ExpansionProjection.projected_endpoint S b a).symm.trans
          ((congrArg (fun t : Option U => t.getD v) he).trans (ExpansionProjection.projected_endpoint S c a))
      have hle : f '' F.neighborSet a ⊆ S.graph.neighborSet (some a) := by
        rintro _ ⟨b,hb,rfl⟩
        change F.Adj a b at hb
        have h' := S.adj_endpoint hb
        rwa [S.endpoint_of_ne h] at h'
      have hd := hF a
      change 3 ≤ (F.neighborSet a).ncard at hd
      rw [← Set.ncard_image_of_injective _ hf] at hd
      exact hd.trans (Set.ncard_le_ncard hle)

/-- A conforming expansion of a finite graph of minimum degree three
is finite and still has minimum degree at least three. -/
theorem finite_minDegree_of_expansion {A B : GraphWithDisks} [Finite A.Vertex]
    (h : Relation.ReflTransGen ConformingStep A B) (hA : MinDegree A.graph 3) :
    Finite B.Vertex ∧ MinDegree B.graph 3 := by
  induction h with
  | refl => exact ⟨inferInstance,hA⟩
  | tail _ h ih =>
    obtain ⟨v,S,_,rfl⟩ := h
    have := ih.1
    exact ⟨inferInstance,S.minDegree_three ih.2⟩

namespace ExpansionProjection

/-- A connected side of a single-edge cut in an original vertex tree
contains at least two distinct original contacts. -/
theorem two_contacts_of_cutSide [Finite U] [Finite V] (P : ExpansionProjection F H)
    (hmin : MinDegree H 3) {a : U} {L : Set V} {u v : V} (hu : u ∈ L)
    (hs : L ⊆ {z | P.project z = a}) (hL : (H.induce L).IsTree)
    (hcut : ∀ ⦃s t⦄, s ∈ L → t ∈ {z | P.project z = a} \ L → H.Adj s t → s = u ∧ t = v) :
    2 ≤ (P.contactSet a L).ncard := by
  classical
  let inst : (H.induce L).LocallyFinite := fun _ => Fintype.ofFinite _
  have one_neighbour : ∃ z ∈ L, ∃ w, ∀ t, P.project t = a → H.Adj z t → t = w := by
    by_cases h : Nontrivial L
    · obtain ⟨s,t,hst,hs₁,ht₁⟩ := hL.exists_ne_and_degree_eq_one
      have hleaf : ∃ z : L, z.val ≠ u ∧ (H.induce L).degree z = 1 := by
        by_cases hsu : s.val = u
        · exact ⟨t,fun he => hst (Subtype.ext (hsu.trans he.symm)),ht₁⟩
        · exact ⟨s,hsu,hs₁⟩
      obtain ⟨z,hzu,hz⟩ := hleaf
      obtain ⟨w,_,huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hz
      refine ⟨z.val,z.property,w.val,fun t ht he => ?_⟩
      by_cases hin : t ∈ L
      · exact congrArg Subtype.val (huniq ⟨t,hin⟩ he)
      · exact (hzu (hcut z.property ⟨ht,hin⟩ he).1).elim
    · have hsub : Subsingleton L := not_nontrivial_iff_subsingleton.mp h
      refine ⟨u,hu,v,fun t ht he => ?_⟩
      by_cases htL : t ∈ L
      · exact (he.ne (congrArg Subtype.val (hsub.elim ⟨u,hu⟩ ⟨t,htL⟩))).elim
      · exact (hcut hu ⟨ht,htL⟩ he).2
  obtain ⟨z,hz,w,hone⟩ := one_neighbour
  let A := H.neighborSet z \ {w}
  have hA : 2 ≤ A.ncard := by
    have h := Set.ncard_le_ncard_sdiff_add_ncard (H.neighborSet z) ({w} : Set V)
    rw [Set.ncard_singleton] at h
    have hh := hmin z
    change 3 ≤ (H.neighborSet z).ncard at hh
    exact show 2 ≤ (H.neighborSet z \ {w}).ncard by omega
  have hne {t : V} (ht : t ∈ A) : P.project z ≠ P.project t := fun h =>
    ht.2 (hone t (h.symm.trans (hs hz)) ht.1)
  have himage : P.project '' A ⊆ P.contactSet a L := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨hs hz ▸ P.adj_of_ne ht.1 (hne ht),z,hz,t,rfl,ht.1⟩
  have hinj : Set.InjOn P.project A := by
    intro s hs' t ht e
    exact (P.unique_contact (show H.Adj z s from hs'.1) ht.1 rfl e (hne hs')).2
  exact hA.trans (hinj.ncard_image ▸ Set.ncard_le_ncard himage)

/-- Each original neighbour has its unique contact on exactly one side
of a fibre cut. -/
theorem contactSet_otherSide (P : ExpansionProjection F H) (a : U) (L : Set V)
    (hs : L ⊆ {z | P.project z = a}) :
    P.contactSet a ({z | P.project z = a} \ L) = F.neighborSet a \ P.contactSet a L := by
  ext b
  constructor
  · rintro ⟨h,x,hx,y,hy,he⟩
    refine ⟨h,?_⟩
    rintro ⟨_,z,hz,t,ht,he'⟩
    obtain ⟨heq,_⟩ := P.unique_contact he he' (hx.1.trans (hs hz).symm) (hy.trans ht.symm)
      (fun e => h.ne (hx.1.symm.trans (e.trans hy)))
    exact hx.2 (heq.symm ▸ hz)
  · rintro ⟨h,hn⟩
    obtain ⟨x,y,hx,hy,he⟩ := P.contact h
    exact ⟨h,x,⟨hx,fun h' => hn ⟨h,x,h',y,hy,he⟩⟩,y,hy,he⟩

end ExpansionProjection

end Paper2.Surfaces.HegdeThomas
