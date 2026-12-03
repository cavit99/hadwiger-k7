module

public import Paper2.ExtHT2018.DiskProjection
public import Paper2.ExtHT2018.OneSplitJump

/-! Realise an original vertex split by retaining one cut in its fibre. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.ExpansionProjection

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {H : SimpleGraph V}

def contactSet (P : ExpansionProjection F H) (a : U) (L : Set V) : Set U :=
  {b | F.Adj a b ∧ ∃ x ∈ L, ∃ y, P.project y = b ∧ H.Adj x y}

def splitOfCut [Finite U] (P : ExpansionProjection F H) (a : U) (L : Set V)
    (hL : 2 ≤ (P.contactSet a L).ncard)
    (hR : 2 ≤ (F.neighborSet a \ P.contactSet a L).ncard) : Split F a where
  first := P.contactSet a L
  subset := fun _ h => h.1
  first_size := hL
  second_size := hR

/-- Contract both sides of a cut of one original vertex fibre and
contract every other fibre to one vertex. -/
theorem exists_minorModel_splitOfCut [Finite U] (P : ExpansionProjection F H) (a : U) (L : Set V)
    (hs : L ⊆ {z | P.project z = a})
    (hcL : (H.induce L).Connected)
    (hcR : (H.induce ({z | P.project z = a} \ L)).Connected)
    (hlink : ∃ x ∈ L, ∃ y ∈ {z | P.project z = a} \ L, H.Adj x y)
    (hL : 2 ≤ (P.contactSet a L).ncard)
    (hR : 2 ≤ (F.neighborSet a \ P.contactSet a L).ncard) :
    ∃ N : MinorModel (P.splitOfCut a L hL hR).graph H,
      N.bag none = {z | P.project z = a} \ L ∧ N.bag (some a) = L ∧
      ∀ b, b ≠ a → N.bag (some b) = {z | P.project z = b} := by
  classical
  let S := P.splitOfCut a L hL hR
  let bag : Option U → Set V
    | none => {z | P.project z = a} \ L
    | some b => if b = a then L else {z | P.project z = b}
  have hfirst : bag (some a) = L := by simp [bag]
  have hold {b : U} (hb : b ≠ a) : bag (some b) = {z | P.project z = b} := by simp [bag,hb]
  have hproject (b : Option U) {z : V} (h : z ∈ bag b) : P.project z = b.getD a := by
    cases b with
    | none => exact h.1
    | some b =>
      by_cases he : b = a
      · subst b
        exact hs (hfirst ▸ h)
      · have hz : z ∈ {z | P.project z = b} := hold he ▸ h
        exact hz
  have hport {b : U} (hab : F.Adj a b) :
      ∃ x ∈ bag (S.endpoint a b), ∃ y ∈ bag (S.endpoint b a), H.Adj x y := by
    rw [S.endpoint_of_ne hab.ne.symm,hold hab.ne.symm]
    by_cases h : b ∈ S.first
    · rw [S.endpoint_of_first h,hfirst]
      exact h.2
    · have he : S.endpoint a b = none := ite_eq_left ⟨rfl,h⟩
      rw [he]
      obtain ⟨x,y,hx,hy,hxy⟩ := P.contact hab
      exact ⟨x,⟨hx,fun h' => h ⟨hab,x,h',y,hy,hxy⟩⟩,y,hy,hxy⟩
  have horig {a' b' : U} (hab : F.Adj a' b') :
      ∃ x ∈ bag (S.endpoint a' b'), ∃ y ∈ bag (S.endpoint b' a'), H.Adj x y := by
    by_cases ha' : a' = a
    · subst a'
      exact hport hab
    · by_cases hb' : b' = a
      · subst b'
        obtain ⟨x,hx,y,hy,hxy⟩ := hport hab.symm
        exact ⟨y,hy,x,hx,hxy.symm⟩
      · rw [S.endpoint_of_ne ha',S.endpoint_of_ne hb',hold ha',hold hb']
        obtain ⟨x,y,hx,hy,hxy⟩ := P.contact hab
        exact ⟨x,hx,y,hy,hxy⟩
  have hnew : ∃ x ∈ bag (some a), ∃ y ∈ bag none, H.Adj x y := hfirst.symm ▸ hlink
  refine ⟨{
    bag := bag
    connected := ?_
    disjoint := ?_
    contact := ?_ },rfl,hfirst,fun _ => hold⟩
  · intro b
    cases b with
    | none => exact hcR
    | some b =>
      by_cases he : b = a
      · subst b
        exact hfirst.symm ▸ hcL
      · exact (hold he).symm ▸ P.connected b
  · intro b c hne
    rw [Set.disjoint_left]
    intro z hz hzc
    have hEq : b.getD a = c.getD a := (hproject b hz).symm.trans (hproject c hzc)
    cases b with
    | none =>
      cases c with
      | none => exact hne rfl
      | some c =>
        have hc : c = a := hEq.symm
        subst c
        exact hz.2 (hfirst ▸ hzc)
    | some b =>
      cases c with
      | none =>
        have hb : b = a := hEq
        subst b
        exact hzc.2 (hfirst ▸ hz)
      | some c => exact hne (congrArg some hEq)
  · intro b c h
    rcases h with (h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) |
      ⟨_,⟨s,t,h,rfl,rfl⟩ | ⟨s,t,h,rfl,rfl⟩⟩
    · exact h.elim
    · exact hnew
    · obtain ⟨x,hx,y,hy,hxy⟩ := hnew
      exact ⟨y,hy,x,hx,hxy.symm⟩
    · exact horig h
    · obtain ⟨x,hx,y,hy,hxy⟩ := horig h
      exact ⟨y,hy,x,hx,hxy.symm⟩

end Paper2.Surfaces.HegdeThomas.ExpansionProjection

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {V : Type} {H : SimpleGraph V}

/-- A jump can be descended by a cut that leaves both disks of the
original edge on the side opposite its initial endpoint. -/
theorem fixed_mesh_K7_of_face_separating_cut
    (P : ExpansionProjection (kleinMesh 4) H) {a b : Vertex 4} (hab : (kleinMesh 4).Adj a b)
    (L : Set V) (hs : L ⊆ {z | P.project z = a})
    (hcL : (H.induce L).Connected)
    (hcR : (H.induce ({z | P.project z = a} \ L)).Connected)
    (hlink : ∃ x ∈ L, ∃ y ∈ {z | P.project z = a} \ L, H.Adj x y)
    (hL : 2 ≤ (P.contactSet a L).ncard)
    (hR : 2 ≤ ((kleinMesh 4).neighborSet a \ P.contactSet a L).ncard)
    (hface : ∀ C ∈ TriangularDisks (kleinMesh 4), C.Adj a b →
      ∀ c, C.Adj a c → c ∈ P.contactSet a L)
    {x y : V} (hx : x ∈ {z | P.project z = a} \ L) (hy : P.project y = b) :
    HasK7Minor (addEdge H x y) := by
  classical
  let S := P.splitOfCut a L hL hR
  obtain ⟨N,hN₀,_,hN⟩ := P.exists_minorModel_splitOfCut a L hs hcL hcR hlink hL hR
  have hx' : x ∈ N.bag none := hN₀.symm ▸ hx
  have hy' : y ∈ N.bag (some b) := (hN b hab.ne.symm).symm ▸ hy
  have hne : x ≠ y := fun h => hab.ne (hx.1.symm.trans ((congrArg P.project h).trans hy))
  let N' : MinorModel S.graph (addEdge H x y) := {
    bag := N.bag
    connected := fun u => (N.connected u).mono (fun _ _ h => Or.inl h)
    disjoint := N.disjoint
    contact := by
      intro u v h
      obtain ⟨z,hz,w,hw,hzw⟩ := N.contact h
      exact ⟨z,hz,w,hw,Or.inl hzw⟩ }
  by_cases hS : S.Conforming (TriangularDisks (kleinMesh 4))
  · have hj : ¬ Confluent (S.disks (TriangularDisks (kleinMesh 4))) none (some b) := by
      rintro ⟨_,⟨C,hC,rfl⟩,hno,hso⟩
      have haC : a ∈ C.verts := S.lift_project_mem C hno
      have hbC : b ∈ C.verts := S.lift_project_mem C hso
      have hab' : C.Adj a b := by
        rw [hC.1]
        exact ⟨haC,hbC,hab⟩
      obtain ⟨⟨s,t⟩,hst,he⟩ := hno
      change S.endpoint s t = none at he
      have hs : s = a := (ExpansionProjection.projected_endpoint S s t).symm.trans
        (congrArg (fun z : Option (Vertex 4) => z.getD a) he)
      subst s
      have hFirst : t ∈ S.first := hface C hC hab' t hst
      exact Option.some_ne_none _ ((S.endpoint_of_first hFirst).symm.trans he)
    have he : (addEdge H x y).Adj x y := Or.inr ⟨hne,Or.inl ⟨rfl,rfl⟩⟩
    apply (fixed_mesh_K7_of_jump_from_split_mate S hab.ne.symm hS hj).trans
    refine ⟨{ bag := N'.bag, connected := N'.connected, disjoint := N'.disjoint, contact := ?_ }⟩
    intro u v h
    rcases h with h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact N'.contact h
    · exact ⟨x,hx',y,hy',he⟩
    · exact ⟨y,hy',x,hx',he.symm⟩
  · exact (fixed_mesh_enlargement_hasK7Minor (.split a S hS)).trans ⟨N'⟩

end Paper2.Surfaces.KleinSquareMesh
