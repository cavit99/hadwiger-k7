module

public import Paper2.ExtHT2018.ConformingCuts

/-! Refine a conforming projection at an edge separating two marks. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.ExpansionProjection

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {H : SimpleGraph V}

/-- Refine an expansion projection by separating two specified points
in one vertex tree. Every lifted disk continues to be tracked, and
the new fibres are still trees. -/
theorem exists_refinement_separating [Finite U] [Finite V] (P : ExpansionProjection F H)
    {D : Disks F} {D' : Disks H} (hD : DiskIntersections D) (hD' : DiskIntersections D')
    (hc : ∀ C ∈ D, IsCircuit C) (hc' : ∀ C ∈ D', IsCircuit C)
    (hcover : ∀ e ∈ H.edgeSet, {C ∈ D' | e ∈ C.edgeSet}.ncard = 2)
    (hmin : MinDegree H 3) (htree : ∀ a, (H.induce {z | P.project z = a}).IsTree)
    (face : D → D') (hs : Function.Surjective face)
    (hface : ∀ C : D, P.Tracks C.val (face C).val)
    {x y : V} (hxy : x ≠ y) (he : P.project x = P.project y) :
    ∃ S : Split F (P.project x), S.Conforming D ∧
      ∃ Q : ExpansionProjection S.graph H,
        Q.project x = some (P.project x) ∧ Q.project y = none ∧
        (∀ z, (Q.project z).getD (P.project x) = P.project z) ∧
        (∀ a, (H.induce {z | Q.project z = a}).IsTree) ∧
        ∃ lift : S.disks D → D', Function.Surjective lift ∧
          (∀ C : S.disks D, Q.Tracks C.val (lift C).val) ∧
          ∀ C : D, lift ⟨S.lift C.val,⟨C.val,C.property,rfl⟩⟩ = face C := by
  classical
  let a := P.project x
  let Z := {z | P.project z = a}
  let X : Z := ⟨x,rfl⟩
  let Y : Z := ⟨y,he.symm⟩
  have hY : Y ∉ ({X} : Set Z) := fun h => hxy (congrArg Subtype.val h.symm)
  have hconn : ((H.induce Z).induce ({X} : Set Z)).Connected := by
    rw [connected_iff]
    refine ⟨fun p q => ?_,⟨⟨X,rfl⟩⟩⟩
    have hp : p.val = X := p.property
    have hq : q.val = X := q.property
    have he : p = q := Subtype.ext (hp.trans hq.symm)
    exact he ▸ Reachable.rfl
  obtain ⟨L,hXL,hYL,hLc,hRc,u,hu,v,hv,hed,honly⟩ :=
    exists_tree_cut (htree a) hconn hY
  let A := (Subtype.val : Z → V) '' L
  let B := Z \ A
  have hsub : A ⊆ Z := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have hrot : (Subtype.val : Z → V) '' Lᶜ = B := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.property,fun ⟨t,ht,he⟩ => hw ((Subtype.ext he : t = w) ▸ ht)⟩
    · rintro ⟨hz,h⟩
      exact ⟨⟨z,hz⟩,fun hn => h ⟨_,hn,rfl⟩,rfl⟩
  have tree (K : Set Z) (hK : ((H.induce Z).induce K).Connected) :
      (H.induce ((Subtype.val : Z → V) '' K)).IsTree := by
    let e : (H.induce Z).induce K ≃g H.induce ((Subtype.val : Z → V) '' K) :=
      ⟨Equiv.Set.image Subtype.val K Subtype.val_injective,fun {_ _} => Iff.rfl⟩
    exact e.isTree_iff.mp ⟨hK,(htree a).2.induce K⟩
  have hTA := tree L hLc
  have hTB : (H.induce B).IsTree := hrot ▸ tree Lᶜ hRc
  have huA : u.val ∈ A := ⟨u,hu,rfl⟩
  have hvB : v.val ∈ B := hrot ▸ (show v.val ∈ (Subtype.val : Z → V) '' Lᶜ from ⟨v,hv,rfl⟩)
  have hcut ⦃p q : V⦄ (hp : p ∈ A) (hq : q ∈ B) (hpq : H.Adj p q) :
      p = u.val ∧ q = v.val := by
    obtain ⟨p,hp,rfl⟩ := hp
    have hq' : q ∈ (Subtype.val : Z → V) '' Lᶜ := hrot.symm ▸ hq
    obtain ⟨q',hqL,rfl⟩ := hq'
    obtain ⟨e₁,e₂⟩ := honly hp hqL hpq
    exact ⟨congrArg Subtype.val e₁,congrArg Subtype.val e₂⟩
  have hBsub : B ⊆ Z := fun _ h => h.1
  have hcomp : Z \ B = A := by
    ext z
    exact ⟨fun h => by by_contra hn; exact h.2 ⟨h.1,hn⟩,fun h => ⟨hsub h,fun hh => hh.2 h⟩⟩
  have ha := P.two_contacts_of_cutSide hmin huA hsub hTA (v := v.val) hcut
  have hb := P.two_contacts_of_cutSide hmin hvB hBsub hTB (v := u.val)
    (fun {_ _} hp hq hpq => (hcut (hcomp ▸ hq) hp hpq.symm).symm)
  rw [P.contactSet_otherSide a A hsub] at hb
  let S := P.splitOfCut a A ha hb
  have hS := P.conforming_splitOfCut hD hD' hc hc' hcover face hs hface hsub ha hb huA hvB hed hcut
  obtain ⟨Q,hQA,hQB,hQold⟩ :=
    P.exists_projection_splitOfCut hsub hTA.1 hTB.1 ha hb huA hvB hed hcut
  have hproj (z : V) : (Q.project z).getD a = P.project z := by
    by_cases hz : P.project z = a
    · by_cases hzA : z ∈ A
      · simpa only [hQA z hzA,Option.getD_some] using hz.symm
      · simpa only [hQB z ⟨hz,hzA⟩,Option.getD_none] using hz.symm
    · simp only [hQold z hz,Option.getD_some]
  have htrees (b : Option U) : (H.induce {z | Q.project z = b}).IsTree := by
    let f : H.induce {z | Q.project z = b} ↪g H.induce {z | P.project z = b.getD a} :=
      ⟨⟨fun z => ⟨z.val,(hproj z.val).symm.trans (congrArg (fun t => t.getD a) z.property)⟩,
        fun _ _ h => Subtype.ext (congrArg (fun z : {z | P.project z = b.getD a} => z.val) h)⟩,
        fun {_ _} => Iff.rfl⟩
    exact ⟨Q.connected b,(htree (b.getD a)).2.embedding f⟩
  have hxA : x ∈ A := ⟨X,hXL rfl,rfl⟩
  have hyB : y ∈ B := ⟨he.symm,fun ⟨z,hz,h⟩ => hYL ((Subtype.ext h : z = Y) ▸ hz)⟩
  have hsurj : ∀ K : S.disks D, ∃ C : D, S.lift C.val = K.val := by
    rintro ⟨_,C,hC,rfl⟩
    exact ⟨⟨C,hC⟩,rfl⟩
  choose orig horig using hsurj
  let lift (K : S.disks D) := face (orig K)
  have hLiftOn (C : D) : lift ⟨S.lift C.val,⟨C.val,C.property,rfl⟩⟩ = face C := by
    let K : S.disks D := ⟨S.lift C.val,⟨C.val,C.property,rfl⟩⟩
    have e : orig K = C := Subtype.ext
      (S.lift_injOn_circuits (hc _ (orig K).property) (hc _ C.property) (horig K))
    exact congrArg face e
  have hLiftSurj : Function.Surjective lift := by
    intro E
    obtain ⟨C,rfl⟩ := hs E
    exact ⟨_,hLiftOn C⟩
  refine ⟨S,hS,Q,hQA x hxA,hQB y hyB,hproj,htrees,lift,hLiftSurj,?_,hLiftOn⟩
  intro K
  rw [← horig K]
  exact P.tracks_splitOfCut hD' hcover htree (lift K).property (hc _ (orig K).property)
    (hc' _ (lift K).property) (hface (orig K)) hsub ha hb huA hvB hed hcut Q hproj
    (hQA u.val huA) (hQB v.val hvB)

end Paper2.Surfaces.HegdeThomas.ExpansionProjection
