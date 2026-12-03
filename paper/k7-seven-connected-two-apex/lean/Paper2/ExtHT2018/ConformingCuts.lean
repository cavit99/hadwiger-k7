module

public import Paper2.ExtHT2018.DiskIntersections
public import Paper2.ExtHT2018.SameFibreJump
public import Paper2.ExtHT2018.SplitTriad

/-! Contracting all but one edge of an original vertex tree retains
a conforming split. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.ExpansionProjection

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {H : SimpleGraph V}

/-- Contract all other fibres and the two sides of one tree cut. The
result has a unique surviving contact over each edge of the split graph. -/
theorem exists_projection_splitOfCut [Finite U] (P : ExpansionProjection F H)
    {a : U} {L : Set V} (hsub : L ⊆ {z | P.project z = a})
    (hcL : (H.induce L).Connected)
    (hcR : (H.induce ({z | P.project z = a} \ L)).Connected)
    (hL : 2 ≤ (P.contactSet a L).ncard) (hR : 2 ≤ (F.neighborSet a \ P.contactSet a L).ncard)
    {u v : V} (hu : u ∈ L) (hv : v ∈ {z | P.project z = a} \ L) (hed : H.Adj u v)
    (hcut : ∀ ⦃x y : V⦄, x ∈ L → y ∈ {z | P.project z = a} \ L → H.Adj x y →
      x = u ∧ y = v) :
    ∃ Q : ExpansionProjection (P.splitOfCut a L hL hR).graph H,
      (∀ z ∈ L, Q.project z = some a) ∧
      (∀ z ∈ {z | P.project z = a} \ L, Q.project z = none) ∧
      ∀ z, P.project z ≠ a → Q.project z = some (P.project z) := by
  classical
  let S := P.splitOfCut a L hL hR
  let q (z : V) : Option U :=
    if P.project z = a ∧ z ∉ L then none else some (P.project z)
  have hqa (z : V) : (q z).getD a = P.project z := by
    by_cases h : P.project z = a ∧ z ∉ L
    · simp [q,h]
    · simp [q,h]
  have qL {z : V} (hz : z ∈ L) : q z = some a := by
    have hz' : P.project z = a := hsub hz
    simp [q,hz',hz]
  have qR {z : V} (hz : z ∈ {z | P.project z = a} \ L) : q z = none := by
    have hz' : P.project z = a := hz.1
    simp [q,hz',hz.2]
  have qold {z : V} (hz : P.project z ≠ a) : q z = some (P.project z) := by
    simp [q,hz]
  obtain ⟨N,hNnone,hNa,hNold⟩ := P.exists_minorModel_splitOfCut a L hsub hcL hcR
    ⟨u,hu,v,hv,hed⟩ hL hR
  have hbag (i : Option U) : N.bag i = {z | q z = i} := by
    ext z
    cases i with
    | none =>
      rw [hNnone]
      change (P.project z = a ∧ z ∉ L) ↔ q z = none
      simp [q]
    | some i =>
      by_cases he : i = a
      · subst i
        rw [hNa]
        refine ⟨qL,fun h => ?_⟩
        have hp := (hqa z).symm.trans (congrArg (fun b => b.getD a) h)
        by_contra hz
        exact Option.some_ne_none _ (h.symm.trans (qR ⟨hp,hz⟩))
      · rw [hNold i he]
        exact ⟨fun h => (qold (fun hz => he (h.symm.trans hz))).trans (congrArg some h),
          fun h => (hqa z).symm.trans (congrArg (fun b => b.getD a) h)⟩
  have port {x y : V} (hxy : H.Adj x y) (hne : P.project x ≠ P.project y) :
      q x = S.endpoint (P.project x) (P.project y) := by
    by_cases he : P.project x = a
    · have hadj : F.Adj a (P.project y) := he ▸ P.adj_of_ne hxy hne
      by_cases hx : x ∈ L
      · rw [qL hx,he,S.endpoint_of_first ⟨hadj,x,hx,y,rfl,hxy⟩]
      · have hnot : P.project y ∉ S.first := by
          rintro ⟨_,x',hx',y',hy',he'⟩
          exact hx ((P.unique_contact hxy he' (he.trans (hsub hx').symm) hy'.symm hne).1.symm ▸ hx')
        rw [qR ⟨he,hx⟩,he]
        exact (ite_eq_left ⟨rfl,hnot⟩).symm
    · rw [qold he,S.endpoint_of_ne he]
  have cut {x y : V} (hxy : H.Adj x y) (hne : q x ≠ q y)
      (he : P.project x = P.project y) :
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    have ha : P.project x = a := by
      by_contra hx
      exact hne ((qold hx).trans ((congrArg some he).trans (qold (fun h => hx (he.trans h))).symm))
    have hb : P.project y = a := he.symm.trans ha
    by_cases hx : x ∈ L <;> by_cases hy : y ∈ L
    · exact (hne ((qL hx).trans (qL hy).symm)).elim
    · exact Or.inl (hcut hx ⟨hb,hy⟩ hxy)
    · exact Or.inr (hcut hy ⟨ha,hx⟩ hxy.symm).symm
    · exact (hne ((qR ⟨ha,hx⟩).trans (qR ⟨hb,hy⟩).symm)).elim
  refine ⟨{
    project := q
    connected := fun i => hbag i ▸ N.connected i
    adj_of_ne := ?_
    contact := ?_
    unique_contact := ?_ },fun _ => qL,fun _ => qR,fun _ => qold⟩
  · intro x y hxy hne
    by_cases he : P.project x = P.project y
    · rcases cut hxy hne he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [qL hu,qR hv]
        exact S.first_mate_adj
      · rw [qR hv,qL hu]
        exact S.first_mate_adj.symm
    · rw [port hxy he,port hxy.symm (Ne.symm he)]
      exact S.adj_endpoint (P.adj_of_ne hxy he)
  · intro i j he
    obtain ⟨x,hx,y,hy,hxy⟩ := N.contact he
    exact ⟨x,y,(show x ∈ {z | q z = i} from hbag i ▸ hx),
      (show y ∈ {z | q z = j} from hbag j ▸ hy),hxy⟩
  · intro x y x' y' hxy hxy' hx hy hn
    have proj (p q' : V) (h : q p = q q') : P.project p = P.project q' :=
      (hqa p).symm.trans ((congrArg (fun z => z.getD a) h).trans (hqa q'))
    have hx' := proj x x' hx
    have hy' := proj y y' hy
    by_cases he : P.project x = P.project y
    · have hn' : q x' ≠ q y' := fun h => hn (hx.trans (h.trans hy.symm))
      rcases cut hxy hn he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        rcases cut hxy' hn' (hx'.symm.trans (he.trans hy')) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨rfl,rfl⟩
      · exact (Option.some_ne_none _ ((qL hu).symm.trans (hx.trans (qR hv)))).elim
      · exact (Option.some_ne_none _ ((qL hu).symm.trans (hx.symm.trans (qR hv)))).elim
      · exact ⟨rfl,rfl⟩
    · exact P.unique_contact hxy hxy' hx' hy' he

private theorem tracked_disks_injective (P : ExpansionProjection F H)
    {D : Disks F} {D' : Disks H} (face : D → D')
    (hC : ∀ C ∈ D, IsCircuit C) (hface : ∀ C : D, P.Tracks C.val (face C).val) :
    Function.Injective face := by
  intro C E he
  apply Subtype.ext
  have eq : (face C).val = (face E).val := congrArg Subtype.val he
  have le {C E : D} (he : (face C).val = (face E).val) {a b : U} (hab : C.val.Adj a b) :
      E.val.Adj a b := by
    obtain ⟨x,y,hx,hy,hadj⟩ := P.contact (C.val.adj_sub hab)
    have hne : P.project x ≠ P.project y :=
      fun h => (C.val.adj_sub hab).ne (hx.symm.trans (h.trans hy))
    have h := ((hface C).adj_project_iff hadj hne).mpr (hx.symm ▸ hy.symm ▸ hab)
    exact hx ▸ hy ▸ ((hface E).adj_project_iff hadj hne).mp (he ▸ h)
  have adj (a b : U) : C.val.Adj a b ↔ E.val.Adj a b :=
    ⟨le eq,le eq.symm⟩
  apply Subgraph.ext
  · ext a
    constructor
    · intro ha
      obtain ⟨b,hb⟩ := (hC C.val C.property).incident ha
      exact ((adj a b).mp hb).fst_mem
    · intro ha
      obtain ⟨b,hb⟩ := (hC E.val E.property).incident ha
      exact ((adj a b).mpr hb).fst_mem
  · funext a b
    exact propext (adj a b)

private theorem disk_contains_covered_edge {D : Disks H} (hmeet : DiskIntersections D)
    (hcover : ∀ e ∈ H.edgeSet, {C ∈ D | e ∈ C.edgeSet}.ncard = 2)
    {C : H.Subgraph} (hC : C ∈ D) {x y : V}
    (hx : x ∈ C.verts) (hy : y ∈ C.verts) (hxy : H.Adj x y) :
    C.Adj x y := by
  obtain ⟨E,R,_,hER⟩ := Set.ncard_eq_two.mp (hcover s(x,y) hxy)
  have hE : E ∈ {C ∈ D | s(x,y) ∈ C.edgeSet} := by rw [hER]; exact Or.inl rfl
  have he : E.Adj x y := hE.2
  by_cases h : C = E
  · exact h.symm ▸ he
  · exact (hmeet hC hE.1 h hxy.ne ⟨hx,he.fst_mem⟩ ⟨hy,he.snd_mem⟩).1

/-- For a single-edge cut in an original vertex tree, the original
disks crossing the split are precisely those whose lifts contain the
retained edge. -/
theorem crosses_splitOfCut_iff [Finite U] (P : ExpansionProjection F H)
    {D : Disks H} (hD : DiskIntersections D)
    (hcover : ∀ e ∈ H.edgeSet, {C ∈ D | e ∈ C.edgeSet}.ncard = 2)
    {C : F.Subgraph} {E : H.Subgraph} (hE : E ∈ D) (hc : IsCircuit E) (hTrack : P.Tracks C E)
    {a : U} {L : Set V} (hsub : L ⊆ {z | P.project z = a})
    (hL : 2 ≤ (P.contactSet a L).ncard) (hR : 2 ≤ (F.neighborSet a \ P.contactSet a L).ncard)
    {u v : V} (hu : u ∈ L) (hv : v ∈ {z | P.project z = a} \ L)
    (hcut : ∀ ⦃x y : V⦄, x ∈ L → y ∈ {z | P.project z = a} \ L → H.Adj x y →
      x = u ∧ y = v) :
    (P.splitOfCut a L hL hR).Crosses C ↔ E.Adj u v := by
  let R := {z | P.project z = a} \ L
  have hRcon := P.contactSet_otherSide a L hsub
  constructor
  · rintro ⟨b,hb,c,hc,hCb,hCc⟩
    have hcb : c ∈ P.contactSet a R := hRcon.symm ▸
      (show c ∈ F.neighborSet a \ P.contactSet a L from ⟨C.adj_sub hCc,hc⟩)
    obtain ⟨_,x,hx,y,hy,hxy⟩ := hb
    obtain ⟨_,s,hs,t,ht,hst⟩ := hcb
    have hxE : x ∈ E.verts := (((hTrack.adj_project_iff hxy
      (fun h => (C.adj_sub hCb).ne ((hsub hx).symm.trans (h.trans hy)))).mpr
      ((hsub hx).symm ▸ hy.symm ▸ hCb))).fst_mem
    have hsE : s ∈ E.verts := (((hTrack.adj_project_iff hst
      (fun h => (C.adj_sub hCc).ne (hs.1.symm.trans (h.trans ht)))).mpr
      (hs.1.symm ▸ ht.symm ▸ hCc))).fst_mem
    let trace := {z : {z // P.project z = a} | z.val ∈ E.verts}
    let side : Set trace := {z | z.val.val ∈ L}
    let s' : trace := ⟨⟨s,hs.1⟩,hsE⟩
    let x' : trace := ⟨⟨x,hsub hx⟩,hxE⟩
    obtain ⟨p⟩ := (hTrack.connected_trace hCb.fst_mem).preconnected s' x'
    obtain ⟨y₁,hy₁,y₂,hy₂,hed,_⟩ := crossing_edge_of_walk (C := side) p
      (show s' ∉ side from hs.2) (show x' ∈ side from hx)
    have hyy : H.Adj y₁.val.val y₂.val.val := hed
    have hpair := hcut hy₂ ⟨y₁.val.property,hy₁⟩ hyy.symm
    exact hpair.1 ▸ hpair.2 ▸ disk_contains_covered_edge hD hcover hE y₂.property y₁.property hyy.symm
  · intro h
    obtain ⟨⟨x,hx,y,hy,hxy⟩,s,hs,t,ht,hst⟩ := exists_disk_ports_across_fibreCut hc hu hv h
      (fun {_ _} hx hy hxy => by rw [(hcut hx hy (E.adj_sub hxy)).1,(hcut hx hy (E.adj_sub hxy)).2])
    have hxy' : P.project x ≠ P.project y := by rw [hsub hx]; exact hy.symm
    have hst' : P.project s ≠ P.project t := by rw [hs.1]; exact ht.symm
    have h₁ : C.Adj a (P.project y) :=
      hsub hx ▸ ((hTrack.adj_project_iff (E.adj_sub hxy) hxy').mp hxy)
    have h₂ : C.Adj a (P.project t) :=
      hs.1 ▸ ((hTrack.adj_project_iff (E.adj_sub hst) hst').mp hst)
    have htR : P.project t ∈ P.contactSet a R := ⟨C.adj_sub h₂,s,hs,t,rfl,E.adj_sub hst⟩
    exact ⟨P.project y,⟨C.adj_sub h₁,x,hx,y,rfl,E.adj_sub hxy⟩,
      P.project t,(hRcon ▸ htR).2,h₁,h₂⟩

/-- A retained edge of an original vertex tree defines a conforming
split after the rest of the vertex trees are contracted. -/
theorem conforming_splitOfCut [Finite U] (P : ExpansionProjection F H)
    {D : Disks F} {D' : Disks H} (hD : DiskIntersections D) (hD' : DiskIntersections D')
    (hc : ∀ C ∈ D, IsCircuit C) (hc' : ∀ C ∈ D', IsCircuit C)
    (hcover : ∀ e ∈ H.edgeSet, {C ∈ D' | e ∈ C.edgeSet}.ncard = 2)
    (face : D → D') (hs : Function.Surjective face) (hface : ∀ C : D, P.Tracks C.val (face C).val)
    {a : U} {L : Set V} (hsub : L ⊆ {z | P.project z = a})
    (hL : 2 ≤ (P.contactSet a L).ncard) (hR : 2 ≤ (F.neighborSet a \ P.contactSet a L).ncard)
    {u v : V} (hu : u ∈ L) (hv : v ∈ {z | P.project z = a} \ L) (hed : H.Adj u v)
    (hcut : ∀ ⦃x y : V⦄, x ∈ L → y ∈ {z | P.project z = a} \ L → H.Adj x y →
      x = u ∧ y = v) :
    (P.splitOfCut a L hL hR).Conforming D := by
  have hiff (C : D) :
      (P.splitOfCut a L hL hR).Crosses C.val ↔ (face C).val.Adj u v :=
    P.crosses_splitOfCut_iff hD' hcover (face C).property (hc' _ (face C).property)
      (hface C) hsub hL hR hu hv hcut
  have hInj := P.tracked_disks_injective face hc hface
  obtain ⟨C,E,hCE,hSet⟩ := Set.ncard_eq_two.mp (hcover s(u,v) hed)
  have hC : C ∈ {T ∈ D' | s(u,v) ∈ T.edgeSet} := by rw [hSet]; exact Or.inl rfl
  have hE : E ∈ {T ∈ D' | s(u,v) ∈ T.edgeSet} := by rw [hSet]; exact Or.inr rfl
  obtain ⟨A,hA'⟩ := hs ⟨C,hC.1⟩
  obtain ⟨B,hB'⟩ := hs ⟨E,hE.1⟩
  have hA : (face A).val = C := congrArg Subtype.val hA'
  have hB : (face B).val = E := congrArg Subtype.val hB'
  have hab : A.val ≠ B.val :=
    fun he => hCE (hA.symm.trans ((congrArg (fun T => (face T).val) (Subtype.ext he)).trans hB))
  have hca : (face A).val.Adj u v := hA.symm ▸ hC.2
  have hcb : (face B).val.Adj u v := hB.symm ▸ hE.2
  have hcrossA := (hiff A).mpr hca
  have hcrossB := (hiff B).mpr hcb
  refine ⟨A.val,A.property,B.val,B.property,hab,hcrossA,hcrossB,?_,?_⟩
  · intro T hT hcross
    have hT' : (face ⟨T,hT⟩).val ∈ {T ∈ D' | s(u,v) ∈ T.edgeSet} :=
      ⟨(face ⟨T,hT⟩).property,(hiff ⟨T,hT⟩).mp hcross⟩
    rw [hSet] at hT'
    exact hT'.imp (fun h => congrArg Subtype.val (hInj (Subtype.ext (h.trans hA.symm))))
      (fun h => congrArg Subtype.val (hInj (Subtype.ext (h.trans hB.symm))))
  · have aA : a ∈ A.val.verts := hsub hu ▸ (hface A).mem_project hca.fst_mem
    have aB : a ∈ B.val.verts := hsub hu ▸ (hface B).mem_project hcb.fst_mem
    ext z
    refine ⟨fun hz => ?_,fun (hz : z = a) => hz.symm ▸ ⟨aA,aB⟩⟩
    by_contra hne
    have haz : a ≠ z := fun h => hne h.symm
    obtain ⟨ha,hb,_⟩ := hD A.property B.property hab haz ⟨aA,aB⟩ hz
    obtain ⟨p,q,hp,hq,hpq⟩ := P.contact (A.val.adj_sub ha)
    have hpq' : P.project p ≠ P.project q := fun he => haz (hp.symm.trans (he.trans hq))
    have heA := ((hface A).adj_project_iff hpq hpq').mpr (hp.symm ▸ hq.symm ▸ ha)
    have heB := ((hface B).adj_project_iff hpq hpq').mpr (hp.symm ▸ hq.symm ▸ hb)
    have hf : (face A).val ≠ (face B).val := fun h => hCE (hA.symm.trans (h.trans hB))
    have only := (hD' (face A).property (face B).property hf hed.ne
      ⟨hca.fst_mem,hcb.fst_mem⟩ ⟨hca.snd_mem,hcb.snd_mem⟩).2.2
    exact (only q ⟨heA.snd_mem,heB.snd_mem⟩).elim
      (fun h => haz (hq ▸ hsub hu ▸ congrArg P.project h.symm))
      (fun h => haz (hq ▸ hv.1 ▸ congrArg P.project h.symm))

/-- Refining a single vertex tree by a cut commutes with tracking each
of its disks. In particular the retained edge may be chosen before
retaining further cuts in the resulting vertex trees. -/
theorem tracks_splitOfCut [Finite U] (P : ExpansionProjection F H)
    {D : Disks H} (hD : DiskIntersections D)
    (hcover : ∀ e ∈ H.edgeSet, {C ∈ D | e ∈ C.edgeSet}.ncard = 2)
    (htree : ∀ a, (H.induce {z | P.project z = a}).IsTree)
    {C : F.Subgraph} {E : H.Subgraph} (hE : E ∈ D)
    (hcC : IsCircuit C) (hcE : IsCircuit E) (hTrack : P.Tracks C E)
    {a : U} {L : Set V} (hsub : L ⊆ {z | P.project z = a})
    (hL : 2 ≤ (P.contactSet a L).ncard) (hR : 2 ≤ (F.neighborSet a \ P.contactSet a L).ncard)
    {u v : V} (hu : u ∈ L) (hv : v ∈ {z | P.project z = a} \ L) (hed : H.Adj u v)
    (hcut : ∀ ⦃x y : V⦄, x ∈ L → y ∈ {z | P.project z = a} \ L → H.Adj x y →
      x = u ∧ y = v)
    (Q : ExpansionProjection (P.splitOfCut a L hL hR).graph H)
    (hproj : ∀ z, (Q.project z).getD a = P.project z)
    (hqu : Q.project u = some a) (hqv : Q.project v = none) :
    Q.Tracks ((P.splitOfCut a L hL hR).lift C) E := by
  classical
  let S := P.splitOfCut a L hL hR
  let K := S.lift C
  have hrec := S.tracks_lift C (fun _ => hcC.incident)
  have hcK : IsCircuit K := S.lift_isCircuit hcC
  have hcross := P.crosses_splitOfCut_iff hD hcover hE hcE hTrack hsub hL hR hu hv hcut
  have hadj {x y : V} (h : H.Adj x y) (hn : Q.project x ≠ Q.project y) :
      E.Adj x y ↔ K.Adj (Q.project x) (Q.project y) := by
    by_cases he : P.project x = P.project y
    · have he' : (Q.project x).getD a = (Q.project y).getD a := (hproj x).trans (he.trans (hproj y).symm)
      rcases Split.split_mates_of_project_eq he' hn with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · obtain ⟨rfl,rfl⟩ := Q.unique_contact h hed.symm (hx.trans hqv.symm) (hy.trans hqu.symm) hn
        rw [hx,hy]
        exact ⟨fun h => ((S.lift_first_mate C).mpr (hcross.mpr h.symm)).symm,
          fun h => (hcross.mp ((S.lift_first_mate C).mp h.symm)).symm⟩
      · obtain ⟨rfl,rfl⟩ := Q.unique_contact h hed (hx.trans hqu.symm) (hy.trans hqv.symm) hn
        rw [hx,hy]
        exact hcross.symm.trans (S.lift_first_mate C).symm
    · have h' : (Q.project x).getD a ≠ (Q.project y).getD a := by simpa only [hproj] using he
      have hq := hrec.adj_project_iff (Q.adj_of_ne h hn) h'
      change K.Adj (Q.project x) (Q.project y) ↔ C.Adj ((Q.project x).getD a) ((Q.project y).getD a) at hq
      rw [hproj,hproj] at hq
      exact (hTrack.adj_project_iff h he).trans hq.symm
  have hmem {x : V} (hx : x ∈ E.verts) : Q.project x ∈ K.verts := by
    obtain ⟨b,hb⟩ := hcC.incident (hTrack.mem_project hx)
    obtain ⟨y,z,hy,hz,hyz⟩ := P.contact (C.adj_sub hb)
    have hn : P.project y ≠ P.project z := fun h => (C.adj_sub hb).ne (hy.symm.trans (h.trans hz))
    have hzE : z ∈ E.verts := ((hTrack.adj_project_iff hyz hn).mpr (hy.symm ▸ hz.symm ▸ hb)).snd_mem
    have hzne : Q.project z ≠ Q.project x :=
      fun h => (C.adj_sub hb).ne ((hproj x).symm.trans ((congrArg (fun z => z.getD a) h.symm).trans
        ((hproj z).trans hz)))
    have hconn : E.coe.Connected := by
      obtain ⟨_,p,_,rfl⟩ := hcE
      exact Subgraph.connected_iff'.mp p.toSubgraph_connected
    obtain ⟨p⟩ := hconn.preconnected ⟨z,hzE⟩ ⟨x,hx⟩
    let cut : Set E.verts := {w | Q.project w.val = Q.project x}
    obtain ⟨s,hs,t,ht,hst,_⟩ := crossing_edge_of_walk (C := cut) p
      (show (⟨z,hzE⟩ : E.verts) ∉ cut from hzne)
      (show (⟨x,hx⟩ : E.verts) ∈ cut from rfl)
    have hn' : Q.project s.val ≠ Q.project t.val := fun h => hs (h.trans ht)
    exact (show Q.project t.val = Q.project x from ht) ▸ ((hadj (E.adj_sub hst) hn').mp hst).snd_mem
  let f (z : E.verts) : K.verts := ⟨Q.project z.val,hmem z.property⟩
  have port {b c : K.verts} (hbc : K.coe.Adj b c) :
      ∃ x : E.verts, ∃ y : E.verts, f x = b ∧ f y = c ∧ E.coe.Adj x y := by
    have hh : K.Adj b.val c.val := hbc
    obtain ⟨x,y,hx,hy,he⟩ := Q.contact (K.adj_sub hh)
    have hne : Q.project x ≠ Q.project y :=
      fun h => hh.ne (hx.symm.trans (h.trans hy))
    have heE : E.Adj x y := (hadj he hne).mpr (hx.symm ▸ hy.symm ▸ hh)
    exact ⟨⟨x,heE.fst_mem⟩,⟨y,heE.snd_mem⟩,Subtype.ext hx,Subtype.ext hy,heE⟩
  refine ⟨{
    project := f
    connected := ?_
    adj_of_ne := ?_
    contact := fun {_ _} h => port h
    unique_contact := ?_ },fun _ => rfl⟩
  · intro b
    let X := {z : E.verts | f z = b}
    let Y := {z | Q.project z = b.val}
    let Z := {z | P.project z = b.val.getD a}
    let incl : H.induce Y →g H.induce Z :=
      ⟨fun z => ⟨z.val,(hproj z.val).symm.trans (congrArg (fun z => z.getD a) z.property)⟩,
        fun {_ _} h => h⟩
    have hi : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (fun z : Z => z.val) h)
    let into (z : Y) (hz : z.val ∈ E.verts) : X :=
      ⟨⟨z.val,hz⟩,Subtype.ext z.property⟩
    have walk {x y : Y} (p : (H.induce Y).Walk x y)
        (hp : ∀ z ∈ p.support, z.val ∈ E.verts) :
        (E.coe.induce X).Reachable (into x (hp _ p.start_mem_support)) (into y (hp _ p.end_mem_support)) := by
      induction p with
      | nil => exact Reachable.rfl
      | @cons x z y h p ih =>
        have hp' (w) (hw : w ∈ p.support) : w.val ∈ E.verts :=
          hp w (List.mem_cons_of_mem _ hw)
        have he : (E.coe.induce X).Adj (into x (hp _ (Walk.start_mem_support _)))
            (into z (hp' _ p.start_mem_support)) :=
          disk_contains_covered_edge hD hcover hE (hp _ (Walk.start_mem_support _))
            (hp' _ p.start_mem_support) h
        exact he.reachable.trans (ih hp')
    rw [connected_iff]
    constructor
    · intro x y
      let x' : Y := ⟨x.val.val,congrArg Subtype.val x.property⟩
      let y' : Y := ⟨y.val.val,congrArg Subtype.val y.property⟩
      obtain ⟨p⟩ := (Q.connected b.val).preconnected x' y'
      let t := p.toPath
      let q : (H.induce Z).Path (incl x') (incl y') := ⟨t.val.map incl,t.property.map hi⟩
      have hmem' := hTrack.path_mem (htree (b.val.getD a)).2 x.val.property y.val.property q
      exact walk t.val (fun w hw => hmem' (incl w) (by
        change incl w ∈ (t.val.map incl).support
        rw [Walk.support_map]
        exact List.mem_map_of_mem hw))
    · obtain ⟨c,hc⟩ := hcK.incident b.property
      obtain ⟨x,_,hx,_,_⟩ := port (b := b) (c := ⟨c,hc.snd_mem⟩) hc
      exact ⟨⟨x,hx⟩⟩
  · intro x y h hne
    have hne' : Q.project x.val ≠ Q.project y.val := fun h => hne (Subtype.ext h)
    exact (hadj (E.adj_sub h) hne').mp h
  · intro x y x' y' he he' hx hy hne
    have hp (x y : E.verts) (h : f x = f y) : Q.project x.val = Q.project y.val := congrArg Subtype.val h
    have hin := Q.unique_contact (E.adj_sub he) (E.adj_sub he') (hp _ _ hx) (hp _ _ hy)
      (fun h => hne (Subtype.ext h))
    exact ⟨Subtype.ext hin.1,Subtype.ext hin.2⟩

end Paper2.Surfaces.HegdeThomas.ExpansionProjection
