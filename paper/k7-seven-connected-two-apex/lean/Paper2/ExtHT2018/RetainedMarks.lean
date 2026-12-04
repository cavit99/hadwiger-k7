module

public import Paper2.ExtHT2018.CrossRefinement

/-! Retain only splits that separate marked vertices. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

private theorem eq_some_of_getD_of_ne {U : Type} {a b : U} {z : Option U}
    (h : z.getD a = b) (hne : b ≠ a) : z = some b := by
  cases z with
  | none => exact (hne h.symm).elim
  | some z => exact congrArg some h

/-- Retaining two added edges under the same projection leaves all old
vertex fibres intact. -/
theorem ExpansionProjection.addEdge_addEdge_isMinor {U V : Type}
    {F : SimpleGraph U} {H : SimpleGraph V} (P : ExpansionProjection F H) (a b c d : V) :
    IsMinor (addEdge (addEdge F (P.project a) (P.project c)) (P.project b) (P.project d))
      (addEdge (addEdge H a c) b d) := by
  let N := P.toMinorModel
  let X := addEdge (addEdge H a c) b d
  have first (h : P.project a ≠ P.project c) : X.Adj a c :=
    Or.inl (Or.inr ⟨fun e => h (congrArg P.project e),Or.inl ⟨rfl,rfl⟩⟩)
  have second (h : P.project b ≠ P.project d) : X.Adj b d :=
    Or.inr ⟨fun e => h (congrArg P.project e),Or.inl ⟨rfl,rfl⟩⟩
  refine ⟨{
    bag := N.bag
    connected := fun i => (N.connected i).mono (fun _ _ h => Or.inl (Or.inl h))
    disjoint := N.disjoint
    contact := ?_ }⟩
  rintro i j ((h | ⟨hne,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) | ⟨hne,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
  · obtain ⟨x,hx,y,hy,h⟩ := N.contact h
    exact ⟨x,hx,y,hy,Or.inl (Or.inl h)⟩
  · exact ⟨a,rfl,c,rfl,first hne⟩
  · exact ⟨c,rfl,a,rfl,(first hne.symm).symm⟩
  · exact ⟨b,rfl,d,rfl,second hne⟩
  · exact ⟨d,rfl,b,rfl,(second hne.symm).symm⟩

theorem ExpansionProjection.ncard_image_refines_split {U V : Type} [Finite U]
    {F : SimpleGraph U} {H : SimpleGraph V} (P : ExpansionProjection F H) {v : U}
    {S : Split F v} (Q : ExpansionProjection S.graph H)
    (hcomp : ∀ z, (Q.project z).getD v = P.project z)
    {M : Set V} {x y : V} (hx : x ∈ M) (hy : y ∈ M)
    (hqx : Q.project x = some v) (hqy : Q.project y = none) :
    (Q.project '' M).ncard = (P.project '' M).ncard + 1 := by
  have h := show Q.project '' M = insert none (some '' (P.project '' M)) from by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      cases he : Q.project t with
      | none => exact Or.inl rfl
      | some b => exact Or.inr ⟨b,⟨t,ht,(hcomp t).symm.trans (congrArg (fun w => w.getD v) he)⟩,rfl⟩
    · rintro (rfl | ⟨b,⟨t,ht,htb⟩,rfl⟩)
      · exact ⟨y,hy,hqy⟩
      · by_cases h : b = v
        · exact ⟨x,hx,hqx.trans (congrArg some h.symm)⟩
        · exact ⟨t,ht,eq_some_of_getD_of_ne ((hcomp t).trans htb) h⟩
  rw [h,Set.ncard_insert_of_notMem,Set.ncard_image_of_injective _ (Option.some_injective _)]
  rintro ⟨_,_,he⟩
  exact Option.some_ne_none _ he

/-- A partial projection of an expansion, together with the disks
on both ends and the marks represented by each of its split fibres. -/
structure MarkedProjection {Base Source : GraphWithDisks}
    (P₀ : ExpansionProjection Base.graph Source.graph)
    (face₀ : Base.disks → Source.disks) (M : Set Source.Vertex)
    (A : GraphWithDisks) where
  expansion : Relation.ReflTransGen ConformingStep Base A
  forward : ExpansionProjection A.graph Source.graph
  back : ExpansionProjection Base.graph A.graph
  comp : ∀ z, back.project (forward.project z) = P₀.project z
  trees : ∀ a, (Source.graph.induce {z | forward.project z = a}).IsTree
  forwardFace : A.disks → Source.disks
  forwardSurj : Function.Surjective forwardFace
  forwardTracks : ∀ C : A.disks, forward.Tracks C.val (forwardFace C).val
  backFace : Base.disks → A.disks
  backTracks : ∀ C : Base.disks, back.Tracks C.val (backFace C).val
  faceComp : ∀ C : Base.disks, forwardFace (backFace C) = face₀ C
  marked : ∀ a, back.project a ∈ P₀.project '' M → a ∈ forward.project '' M
  unrepresented : ∀ a b, back.project a = back.project b →
    back.project a ∉ P₀.project '' M → a = b

namespace MarkedProjection

variable {Base Source A : GraphWithDisks}
variable {P₀ : ExpansionProjection Base.graph Source.graph}
variable {face₀ : Base.disks → Source.disks} {M : Set Source.Vertex}

def initial (trees : ∀ a, (Source.graph.induce {z | P₀.project z = a}).IsTree)
    (hs : Function.Surjective face₀)
    (htracks : ∀ C : Base.disks, P₀.Tracks C.val (face₀ C).val) :
    MarkedProjection P₀ face₀ M Base where
  expansion := .refl
  forward := P₀
  back := ExpansionProjection.refl Base.graph
  comp := fun _ => rfl
  trees := trees
  forwardFace := face₀
  forwardSurj := hs
  forwardTracks := htracks
  backFace := id
  backTracks C := ⟨ExpansionProjection.refl C.val.coe,fun _ => rfl⟩
  faceComp := fun _ => rfl
  marked := fun _ h => h
  unrepresented := fun _ _ h _ => h

theorem refine [Finite Base.Vertex] [Finite Source.Vertex]
    (P : MarkedProjection P₀ face₀ M A)
    (hBase : DiskIntersections Base.disks) (hSource : DiskIntersections Source.disks)
    (hc : ∀ C ∈ Base.disks, IsCircuit C) (hc' : ∀ C ∈ Source.disks, IsCircuit C)
    (hcover : ∀ e ∈ Source.graph.edgeSet, {C ∈ Source.disks | e ∈ C.edgeSet}.ncard = 2)
    (hmin : MinDegree Source.graph 3)
    {x y : Source.Vertex} (hx : x ∈ M) (hy : y ∈ M)
    (hxy : x ≠ y) (he : P.forward.project x = P.forward.project y) :
    ∃ S : Split A.graph (P.forward.project x), S.Conforming A.disks ∧
      ∃ Q : MarkedProjection P₀ face₀ M ⟨Option A.Vertex,S.graph,S.disks A.disks⟩,
        Q.forward.project x = some (P.forward.project x) ∧ Q.forward.project y = none ∧
        Q.back.project (some (P.forward.project x)) = Q.back.project none ∧
        (Q.forward.project '' M).ncard = (P.forward.project '' M).ncard + 1 := by
  classical
  obtain ⟨hA,hcircuits⟩ := circuits_of_conforming_expansion P.expansion hc
  obtain ⟨S,hS,Q,hqx,hqy,hQ,hTree,newFace,hSurj,hTracks,hLift⟩ :=
    P.forward.exists_refinement_separating (diskIntersections_of_expansion P.expansion hBase)
      hSource hcircuits hc' hcover hmin P.trees P.forwardFace P.forwardSurj P.forwardTracks hxy he
  let a := P.forward.project x
  let R := P.back.comp (ExpansionProjection.ofSplit S)
  have hRep : P.back.project a ∈ P₀.project '' M := ⟨x,hx,(P.comp x).symm⟩
  refine ⟨S,hS,{
      expansion := .tail P.expansion ⟨a,S,hS,rfl⟩
      forward := Q
      back := R
      comp := fun z => (congrArg P.back.project (hQ z)).trans (P.comp z)
      trees := hTree
      forwardFace := newFace
      forwardSurj := hSurj
      forwardTracks := hTracks
      backFace := fun C => ⟨S.lift (P.backFace C).val,⟨_,(P.backFace C).property,rfl⟩⟩
      backTracks := fun C => (P.backTracks C).comp
        (S.tracks_lift (P.backFace C).val (fun _ => (hcircuits _ (P.backFace C).property).incident))
      faceComp := fun C => (hLift (P.backFace C)).trans (P.faceComp C)
      marked := ?_
      unrepresented := ?_ },hqx,hqy,rfl,P.forward.ncard_image_refines_split Q hQ hx hy hqx hqy⟩
  · rintro (_ | b) hb
    · exact ⟨y,hy,hqy⟩
    · by_cases h : b = a
      · exact ⟨x,hx,hqx.trans (congrArg some h.symm)⟩
      · obtain ⟨z,hz,hzB⟩ := P.marked b hb
        exact ⟨z,hz,eq_some_of_getD_of_ne ((hQ z).trans hzB) h⟩
  · intro b c hbc hnone
    have hEq : b.getD a = c.getD a := P.unrepresented _ _ hbc hnone
    by_contra hn
    rcases Split.split_mates_of_project_eq hEq hn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact hnone hRep

/-- If some marks are still identified, refine until all are distinct.
The last split has a mark at each of its two new vertices. -/
theorem exists_refinement_with_last [Finite Base.Vertex] [Finite Source.Vertex]
    (P : MarkedProjection P₀ face₀ M A)
    (hBase : DiskIntersections Base.disks) (hSource : DiskIntersections Source.disks)
    (hc : ∀ C ∈ Base.disks, IsCircuit C) (hc' : ∀ C ∈ Source.disks, IsCircuit C)
    (hcover : ∀ e ∈ Source.graph.edgeSet, {C ∈ Source.disks | e ∈ C.edgeSet}.ncard = 2)
    (hmin : MinDegree Source.graph 3) (hn : ¬ Set.InjOn P.forward.project M) :
    ∃ (B : GraphWithDisks) (_P : MarkedProjection P₀ face₀ M B)
      (v : B.Vertex) (S : Split B.graph v), S.Conforming B.disks ∧
      ∃ Q : MarkedProjection P₀ face₀ M ⟨Option B.Vertex,S.graph,S.disks B.disks⟩,
        some v ∈ Q.forward.project '' M ∧ none ∈ Q.forward.project '' M ∧
        Q.back.project (some v) = Q.back.project none ∧
        Set.InjOn Q.forward.project M := by
  classical
  let Goal : Prop :=
    ∃ (B : GraphWithDisks) (_P : MarkedProjection P₀ face₀ M B)
      (v : B.Vertex) (S : Split B.graph v), S.Conforming B.disks ∧
      ∃ Q : MarkedProjection P₀ face₀ M ⟨Option B.Vertex,S.graph,S.disks B.disks⟩,
        some v ∈ Q.forward.project '' M ∧ none ∈ Q.forward.project '' M ∧
        Q.back.project (some v) = Q.back.project none ∧
        Set.InjOn Q.forward.project M
  have aux (n : ℕ) : ∀ B (P : MarkedProjection P₀ face₀ M B),
      M.ncard - (P.forward.project '' M).ncard = n → ¬ Set.InjOn P.forward.project M → Goal := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro B P hEq hbad
      have ex : ∃ x ∈ M, ∃ y ∈ M, P.forward.project x = P.forward.project y ∧ x ≠ y := by
        by_contra! hn
        exact hbad (fun x hx y hy h => hn x hx y hy h)
      obtain ⟨x,hx,y,hy,he,hne⟩ := ex
      obtain ⟨S,hS,Q,hqx,hqy,hmates,hmore⟩ := P.refine hBase hSource hc hc' hcover hmin hx hy hne he
      by_cases hQ : Set.InjOn Q.forward.project M
      · exact ⟨B,P,_,S,hS,Q,⟨x,hx,hqx⟩,⟨y,hy,hqy⟩,hmates,hQ⟩
      · have hncard : (Q.forward.project '' M).ncard ≤ M.ncard := Set.ncard_image_le
        exact ih _ (by omega) _ Q rfl hQ
  exact aux _ A P rfl hn

end MarkedProjection

end Paper2.Surfaces.HegdeThomas
