module

public import Paper2.HighTangle.AnnulusPartition

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

private theorem linkage_edges_subset {X Y : Set V} (P : SourceLinkage G X Y) :
    P.edges ⊆ G.edgeSet := by
  intro e he
  obtain ⟨x, hx⟩ := mem_iUnion.1 he
  exact (P.walk x).edges_subset_edgeSet hx

/-- Choose a minimum linkage and discard the vertices and edges unused
by it and the rings. Apply the annular no-return argument on the
remaining graph, while retaining the original terminal sets. -/
theorem exists_annular_linkage_without_return [Finite V] (dkw : DKW2012_5_1)
    {X Y : Set V} (P₀ : SourceLinkage G X Y)
    (hP₀ : Function.Bijective (fun x : X => (⟨P₀.finish x, P₀.finish_mem x⟩ : Y)))
    (E : Set (Sym2 V)) (hEG : E ⊆ G.edgeSet)
    (hReach : ∀ (P : SourceLinkage G X Y),
      (∀ y : Y, ∃ x : X, P.finish x = y.val) →
      ∀ v ∈ (fromEdgeSet E).support,
        ∃ x : X, ∃ u ∈ (P.walk x).support, (fromEdgeSet E).Reachable v u)
    (hTerm : ∀ v ∈ X ∪ Y, ∀ u, (fromEdgeSet E).Adj v u → False)
    (C I : Fin (X.ncard + 2) → Set V)
    (hC : ∀ i, ((fromEdgeSet E).induce (C i)).Connected)
    (hCS : ∀ i, C i ⊆ (fromEdgeSet E).support)
    (hCC : Pairwise fun i j => Disjoint (C i) (C j))
    (hIC : ∀ i, Disjoint (I i) (C i)) (hsep : ∀ i, boundary G (I i) ⊆ C i)
    (hX : ∀ i, X ⊆ I i) (hY : ∀ i, Disjoint Y (I i ∪ C i))
    (hZones : ∀ i u v, (fromEdgeSet E).Adj u v → (u ∈ C i ↔ v ∈ C i) ∧ (u ∈ I i ↔ v ∈ I i)) :
    ∃ P : SourceLinkage G X Y,
      Function.Bijective (fun x : X => (⟨P.finish x, P.finish_mem x⟩ : Y)) ∧
      ∀ (x : X) (k l : ℕ), k < l → l ≤ (P.walk x).length →
      (∀ i, (P.walk x).getVert k ∉ I i ∪ C i) →
      (∀ i, (P.walk x).getVert l ∈ I i) → False := by
  classical
  let cost (n : ℕ) := ∃ P : SourceLinkage G X Y,
    Function.Bijective (fun x : X => (⟨P.finish x, P.finish_mem x⟩ : Y)) ∧ (P.edges ∪ E).ncard = n
  have hex : ∃ n, cost n := ⟨_, P₀, hP₀, rfl⟩
  obtain ⟨P, hbij, hcost⟩ := Nat.find_spec hex
  have hmin (Q : SourceLinkage G X Y)
      (hQ : Function.Bijective (fun x : X => (⟨Q.finish x, Q.finish_mem x⟩ : Y))) :
      (P.edges ∪ E).ncard ≤ (Q.edges ∪ E).ncard := hcost.symm ▸ Nat.find_min' hex ⟨Q, hQ, rfl⟩
  refine ⟨P, hbij, ?_⟩
  let K := fromEdgeSet E
  let U : Set V := (⋃ x : X, walkVertices (P.walk x)) ∪ K.support
  let H := fromEdgeSet (P.edges ∪ E)
  have hGH : H ≤ G := (fromEdgeSet_le G).2 (sdiff_subset.trans (union_subset (linkage_edges_subset P) hEG))
  have hKH : K ≤ H := fromEdgeSet_mono subset_union_right
  have hpU (x : X) : ∀ v ∈ (P.walk x).support, v ∈ U := fun _ hv => Or.inl (mem_iUnion.2 ⟨x, hv⟩)
  have hXU : X ⊆ U := fun v hv => hpU ⟨v, hv⟩ v (P.walk ⟨v, hv⟩).start_mem_support
  have hYU : Y ⊆ U := by
    intro v hv
    obtain ⟨x, h⟩ := hbij.2 ⟨v, hv⟩
    have he : P.finish x = v := congrArg Subtype.val h
    exact he ▸ hpU x _ (P.walk x).end_mem_support
  let X' : Set U := Subtype.val ⁻¹' X
  let Y' : Set U := Subtype.val ⁻¹' Y
  let ex : X' ≃ X := ⟨fun x => ⟨x.val.val, x.property⟩,
    fun x => ⟨⟨x.val, hXU x.property⟩, x.property⟩, fun _ => rfl, fun _ => rfl⟩
  let ey : Y' ≃ Y := ⟨fun y => ⟨y.val.val, y.property⟩,
    fun y => ⟨⟨y.val, hYU y.property⟩, y.property⟩, fun _ => rfl, fun _ => rfl⟩
  let end' (x : X') : Y' := ey.symm ⟨P.finish (ex x), P.finish_mem (ex x)⟩
  have hpH (x : X) (e : Sym2 V) (he : e ∈ (P.walk x).edges) : e ∈ H.edgeSet := by
    have heG := (P.walk x).edges_subset_edgeSet he
    change e ∈ (fromEdgeSet (P.edges ∪ E)).edgeSet
    rw [edgeSet_fromEdgeSet]
    exact ⟨Or.inl (mem_iUnion.2 ⟨x, he⟩), G.not_isDiag_of_mem_edgeSet heG⟩
  let p (x : X') := (P.walk (ex x)).transfer H (hpH (ex x))
  have hp' (x : X') : ∀ v ∈ (p x).support, v ∈ U := by
    intro v hv
    apply hpU (ex x)
    exact (Walk.support_transfer _ _ ▸ hv)
  let H' := H.induce U
  let walk' (x : X') : H'.Walk x.val (end' x).val := (p x).induce U (hp' x)
  let inc : H' →g H := (Embedding.induce U).toHom
  have hWalk (x : X') : (walk' x).map inc = p x := Walk.map_induce _ _
  have hpSupport (x : X') : (walk' x).support.map Subtype.val = (P.walk (ex x)).support := by
    change (walk' x).support.map inc = _
    rw [← Walk.support_map, hWalk]
    exact Walk.support_transfer _ _
  have hpEdges (x : X') : (walk' x).edges.map (Sym2.map Subtype.val) = (P.walk (ex x)).edges := by
    change (walk' x).edges.map (Sym2.map inc) = _
    rw [← Walk.edges_map, hWalk]
    exact Walk.edges_transfer _ _
  let P' : SourceLinkage H' X' Y' := {
    finish := fun x => (end' x).val
    finish_mem := fun x => (end' x).property
    walk := walk'
    isPath := fun x => (Walk.isPath_def _).2 (by
      apply List.Nodup.of_map (f := Subtype.val)
      rw [hpSupport]
      exact (P.isPath (ex x)).support_nodup)
    disjoint := fun a b hab => Set.disjoint_left.2 fun v ha hb =>
      Set.disjoint_left.1 (P.disjoint (ex.injective.ne hab))
        (hpSupport a ▸ List.mem_map_of_mem ha) (hpSupport b ▸ List.mem_map_of_mem hb) }
  have hBij' : Function.Bijective (fun a : X' => (⟨P'.finish a, P'.finish_mem a⟩ : Y')) :=
    ey.symm.bijective.comp (hbij.comp ex.bijective)
  let edgeMap : Sym2 U → Sym2 V := Sym2.map Subtype.val
  have hEdgeInj : Function.Injective edgeMap := Sym2.map.injective Subtype.val_injective
  let E' : Set (Sym2 U) := edgeMap ⁻¹' E
  have hEE : edgeMap '' E' = E := by
    apply subset_antisymm (image_preimage_subset _ _)
    intro e he
    induction e using Sym2.inductionOn with
    | hf u v =>
      have haG := G.mem_edgeSet.1 (hEG he)
      have hk : K.Adj u v := ⟨he, haG.ne⟩
      let u' : U := ⟨u, Or.inr ⟨v, hk⟩⟩
      let v' : U := ⟨v, Or.inr ⟨u, hk.symm⟩⟩
      exact ⟨s(u', v'), he, rfl⟩
  have hE'G : E' ⊆ H'.edgeSet := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf u v =>
      have he' : s(u.val, v.val) ∈ E := he
      exact H'.mem_edgeSet.2 (hKH ⟨he', (G.mem_edgeSet.1 (hEG he')).ne⟩)
  have hP'P : edgeMap '' P'.edges = P.edges := by
    ext e
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨x', hx'⟩ := mem_iUnion.1 hd
      exact mem_iUnion.2 ⟨ex x', hpEdges x' ▸ List.mem_map_of_mem hx'⟩
    · intro he
      obtain ⟨x, hx⟩ := mem_iUnion.1 he
      obtain ⟨x', rfl⟩ := ex.surjective x
      have hm : e ∈ (walk' x').edges.map edgeMap := hpEdges x' ▸ hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
      exact ⟨d, mem_iUnion.2 ⟨x', hd⟩, rfl⟩
  have hhost' : ∀ e ∈ H'.edgeSet, e ∈ P'.edges ∨ e ∈ E' := by
    intro e he
    have heP : edgeMap e ∈ P.edges ∪ E := by
      induction e using Sym2.inductionOn with
      | hf u v =>
        exact (show H.Adj u.val v.val from H'.mem_edgeSet.1 he).1
    rw [← hP'P, ← hEE, ← image_union] at heP
    obtain ⟨d, hd, hh⟩ := heP
    exact hEdgeInj hh ▸ hd
  let embed : H' →g G := (Hom.ofLE hGH).comp inc
  have hmin' (Q : SourceLinkage H' X' Y')
      (hQ : Function.Bijective (fun x : X' => (⟨Q.finish x, Q.finish_mem x⟩ : Y'))) :
      (P'.edges ∪ E').ncard ≤ (Q.edges ∪ E').ncard := by
    let Qend (x : X) : Y := ey ⟨Q.finish (ex.symm x), Q.finish_mem (ex.symm x)⟩
    let qw (x : X) : G.Walk x.val (Qend x).val :=
      ((Q.walk (ex.symm x)).map embed).copy (congrArg Subtype.val (ex.apply_symm_apply x)) rfl
    have hqw (x : X) : (qw x).support = (Q.walk (ex.symm x)).support.map Subtype.val := by
      rw [show (qw x).support = ((Q.walk (ex.symm x)).map embed).support from Walk.support_copy ..,
        Walk.support_map]
      rfl
    let L : SourceLinkage G X Y := {
      finish := fun x => (Qend x).val
      finish_mem := fun x => (Qend x).property
      walk := qw
      isPath := fun x => (Walk.isPath_def _).2 (hqw x ▸ (Q.isPath (ex.symm x)).support_nodup.map Subtype.val_injective)
      disjoint := fun a b hab => Set.disjoint_left.2 fun v hv hw => by
        rw [hqw a] at hv
        rw [hqw b] at hw
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        obtain ⟨u', hu', he⟩ := List.mem_map.1 hw
        exact Set.disjoint_left.1 (Q.disjoint (ex.symm.injective.ne hab)) hu (Subtype.ext he ▸ hu') }
    have hLE : L.edges = edgeMap '' Q.edges := by
      have hqwE (x : X) : (qw x).edges = (Q.walk (ex.symm x)).edges.map edgeMap := by
        rw [show (qw x).edges = ((Q.walk (ex.symm x)).map embed).edges from Walk.edges_copy .., Walk.edges_map]
        rfl
      ext e
      constructor
      · intro he
        obtain ⟨x, hx⟩ := mem_iUnion.1 he
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (hqwE x ▸ hx)
        exact ⟨d, mem_iUnion.2 ⟨ex.symm x, hd⟩, rfl⟩
      · rintro ⟨d, hd, rfl⟩
        obtain ⟨x', hx'⟩ := mem_iUnion.1 hd
        obtain ⟨x, rfl⟩ := ex.symm.surjective x'
        exact mem_iUnion.2 ⟨x, (hqwE x).symm ▸ List.mem_map_of_mem hx'⟩
    have h := hmin L (ey.bijective.comp (hQ.comp ex.symm.bijective))
    rw [hLE, ← hP'P, ← hEE, ← image_union, ← image_union,
      hEdgeInj.injOn.ncard_image, hEdgeInj.injOn.ncard_image] at h
    exact h
  have hK' (a b : U) : (fromEdgeSet E').Adj a b ↔ K.Adj a.val b.val := by
    change (s(a, b) ∈ E' ∧ a ≠ b) ↔ s(a.val, b.val) ∈ E ∧ a.val ≠ b.val
    rw [Subtype.coe_ne_coe]
    rfl
  have hReach' (a : U) : ∃ x : X', ∃ u ∈ (P'.walk x).support, (fromEdgeSet E').Reachable a u := by
    rcases a.property with ha | ha
    · obtain ⟨x, hx⟩ := mem_iUnion.1 ha
      obtain ⟨x', rfl⟩ := ex.surjective x
      have hm : a.val ∈ (walk' x').support.map Subtype.val := (hpSupport x').symm ▸ hx
      obtain ⟨u, hu, he⟩ := List.mem_map.1 hm
      exact ⟨x', u, hu, Subtype.ext he ▸ .rfl⟩
    · have hSurj (b : Y) : ∃ x : X, P.finish x = b.val := by
        obtain ⟨x, he⟩ := hbij.2 b
        exact ⟨x, congrArg Subtype.val he⟩
      obtain ⟨x, u, hu, ⟨p⟩⟩ := hReach P hSurj a.val ha
      obtain ⟨x', rfl⟩ := ex.surjective x
      have hm : u ∈ (walk' x').support.map Subtype.val := (hpSupport x').symm ▸ hu
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hm
      have hPathS (v : V) (hv : v ∈ p.support) : v ∈ U := by
        rcases (p.mem_support_iff_exists_mem_edges).1 hv with he | ⟨e, he, ve⟩
        · exact he ▸ hpU (ex x') _ hu
        · induction e using Sym2.inductionOn with
          | hf z w =>
            have hK := K.mem_edgeSet.1 (p.edges_subset_edgeSet he)
            rcases Sym2.mem_iff.1 ve with rfl | rfl
            · exact Or.inr ⟨_, hK⟩
            · exact Or.inr ⟨_, hK.symm⟩
      let iso : K.induce U →g fromEdgeSet E' := ⟨id, fun {a b} h => (hK' a b).2 h⟩
      exact ⟨x', u', hu', ⟨(p.induce U hPathS).map iso⟩⟩
  have hncard : X'.ncard = X.ncard := by
    simp only [← Nat.card_coe_set_eq]
    exact Nat.card_congr ex
  let index (i : Fin (X'.ncard + 2)) : Fin (X.ncard + 2) := i.cast (by rw [hncard])
  have hinj : Function.Injective index := Fin.cast_injective _
  let C' := fun i => (Subtype.val : U → V) ⁻¹' C (index i)
  let I' := fun i => (Subtype.val : U → V) ⁻¹' I (index i)
  have hc' (i) : (H'.induce (C' i)).Connected := by
    let emb : K.induce (C (index i)) →g H'.induce (C' i) :=
      ⟨fun v => ⟨⟨v.val, Or.inr (hCS (index i) v.property)⟩, v.property⟩, fun h => hKH h⟩
    exact (hC (index i)).map emb (fun v => ⟨⟨v.val.val, v.property⟩, rfl⟩)
  have hDis' : Pairwise fun i j => Disjoint (C' i) (C' j) :=
    fun _ _ h => (hCC (hinj.ne h)).preimage _
  have hBd' (i) : boundary H' (I' i) ⊆ C' i := by
    rintro v ⟨hv, u, hu, huv⟩
    exact hsep (index i) ⟨hv, u.val, hu, hGH huv⟩
  intro x k l hkl hl hout hin
  let x' := ex.symm x
  have hLen : (P'.walk x').length = (P.walk x).length := by
    have h := congrArg List.length (hpSupport x')
    rw [show ex x' = x from ex.apply_symm_apply x] at h
    simpa only [List.length_map, Walk.length_support, Nat.add_right_cancel_iff] using h
  have hVert (j : ℕ) (hj : j ≤ (P.walk x).length) :
      ((P'.walk x').getVert j).val = (P.walk x).getVert j := by
    have h := congrArg (fun l : List V => l[j]?) (hpSupport x')
    have hr : (walk' x').length = (P.walk x).length := hLen
    have he : ex x' = x := ex.apply_symm_apply x
    rw [he, List.getElem?_map, ← (walk' x').getVert_eq_support_getElem? (hr.symm ▸ hj),
      ← (P.walk x).getVert_eq_support_getElem? hj] at h
    exact Option.some.inj h
  apply minimum_annular_linkage_no_return dkw P' hBij' E' hE'G hhost' hmin' hReach'
    (fun v hv u h => hTerm v.val hv u.val ((hK' v u).1 h)) C' I' hc' hDis'
    (fun i => (hIC (index i)).preimage _) hBd' (fun i _ h => hX (index i) h)
    (fun i => (hY (index i)).preimage _)
    (fun i u v h => hZones (index i) u.val v.val ((hK' u v).1 h))
    x' hkl (hLen.symm ▸ hl)
  · intro i h
    change ((P'.walk x').getVert k).val ∈ I (index i) ∪ C (index i) at h
    rw [hVert k (hkl.le.trans hl)] at h
    exact hout (index i) h
  · intro i
    change ((P'.walk x').getVert l).val ∈ I (index i)
    rw [hVert l hl]
    exact hin (index i)

end Paper2.HighTangle
