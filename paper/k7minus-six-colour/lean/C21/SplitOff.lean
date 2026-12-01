import C21.DegreeFive
import C21.Restriction

/-! Restoring a deleted vertex and removing its replacement edge.
The image contains every old vertex except the restored one. -/

namespace C21.Graph.DegreeFive

open RootedSeparation FragmentEnd SixConnectivity LocalRooted

variable {G J : Graph}

structure SplitOff (G J : Graph) (v a b : Fin G.n) where
  f : Fin J.n → Fin G.n
  inj : Function.Injective f
  avoids : ∀ i, f i ≠ v
  onto : ∀ w, w ≠ v → ∃ i, f i = w
  adj : ∀ i j, J.graph.Adj i j ↔ G.graph.Adj (f i) (f j) ∨ s(f i,f j) = s(a,b)

variable {v a b : Fin G.n} (F : SplitOff G J v a b)

private theorem touch {K : Graph} (U : Finset (Fin K.n)) (i j : Fin K.n) :
    s(i,j) ∈ incidentEdges K.graph U ↔ K.graph.Adj i j ∧ (i ∈ U ∨ j ∈ U) := by
  rw [mem_incidentEdges]
  simp only [Sym2.mem_iff]
  constructor
  · rintro ⟨edge,z,hz,h|h⟩
    · exact ⟨edge,Or.inl (h ▸ hz)⟩
    · exact ⟨edge,Or.inr (h ▸ hz)⟩
  · rintro ⟨edge,h|h⟩
    · exact ⟨edge,i,h,Or.inl rfl⟩
    · exact ⟨edge,j,h,Or.inr rfl⟩

private theorem SplitOff.sep {U W : Finset (Fin J.n)} (apart : J.Separated U W) :
    G.Separated (U.image F.f) (W.image F.f) := by
  classical
  constructor
  · apply Finset.disjoint_left.mpr
    intro z hz hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hw
    exact Finset.disjoint_left.mp apart.1 hi (F.inj eq ▸ hj)
  · intro z hz w hw edge
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    exact apart.2 i hi j hj ((F.adj _ _).mpr (.inl edge))

private theorem SplitOff.bound {U W : Finset (Fin J.n)} (hu : U.Nonempty) (hw : W.Nonempty)
    (five : KConnected 5 G) (apart : J.Separated U W) (small : (J.boundary U).card ≤ 4) :
    G.boundary (U.image F.f) = insert v ((J.boundary U).image F.f) := by
  classical
  have lower := five.2 _ _ (hu.image F.f) (hw.image F.f) (F.sep apart)
  have upper : (insert v ((J.boundary U).image F.f)).card ≤ 5 :=
    (Finset.card_insert_le _ _).trans (by have := Finset.card_image_le (s := J.boundary U) (f := F.f); omega)
  apply Finset.eq_of_subset_of_card_le _ (upper.trans lower)
  intro w wh
  obtain ⟨outside,z,hz,zw⟩ := (mem_vertexBoundary _ _ _).mp wh
  by_cases hit : w = v
  · simp [hit]
  obtain ⟨j,rfl⟩ := F.onto w hit
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,(mem_vertexBoundary _ _ _).mpr
    ⟨fun hj => outside (Finset.mem_image_of_mem _ hj),i,hi,(F.adj _ _).mpr (.inl zw)⟩,rfl⟩)

open Classical in
private theorem SplitOff.count (S : Finset (Fin J.n)) (va : G.graph.Adj v a)
    (vb : G.graph.Adj v b) :
    let U := S.image F.f
    let N := U.filter (G.graph.Adj v)
    let c := if a ∈ U ∨ b ∈ U then 1 else 0
    J.incident S + N.card ≤ G.incident U + c ∧ c ≤ N.card := by
  classical
  let U := S.image F.f
  let N := U.filter (G.graph.Adj v)
  let K := (incidentEdges J.graph S).image (Sym2.map F.f)
  let E := N.image (fun w => s(v,w))
  let I := incidentEdges G.graph U
  have extras : E ⊆ I := by
    intro e he
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨wu,vw⟩ := Finset.mem_filter.mp hw
    exact (touch _ _ _).mpr ⟨vw,Or.inr wu⟩
  have dis : Disjoint K E := by
    apply Finset.disjoint_left.mpr
    intro e he hE
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp hE
    induction p using Sym2.inductionOn with
    | _ i j =>
      change s(v,w) = s(F.f i,F.f j) at eq
      rcases Sym2.eq_iff.mp eq with h | h
      · exact F.avoids i h.1.symm
      · exact F.avoids j h.1.symm
  have cc : K.card = J.incident S :=
    Finset.card_image_of_injective _ (Sym2.map.injective F.inj)
  have ce : E.card = N.card := Finset.card_image_of_injective _ (by
    intro u w eq
    rcases Sym2.eq_iff.mp eq with h | h
    · exact h.2
    · exact h.2.trans h.1)
  have le (Z : Finset (Sym2 (Fin G.n))) (kz : K ⊆ Z) (ez : E ⊆ Z) :
      J.incident S + N.card ≤ Z.card := by
    have h := Finset.card_le_card (Finset.union_subset kz ez)
    rwa [Finset.card_union_of_disjoint dis,cc,ce] at h
  have casesK {e : Sym2 (Fin G.n)} (he : e ∈ K) :
      e ∈ I ∨ (e = s(a,b) ∧ (a ∈ U ∨ b ∈ U)) := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    induction p using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨ed,hi⟩ := (touch _ _ _).mp hp
      have part : F.f i ∈ U ∨ F.f j ∈ U := hi.imp (Finset.mem_image_of_mem _) (Finset.mem_image_of_mem _)
      rcases (F.adj i j).mp ed with adj | eq
      · exact .inl ((touch _ _ _).mpr ⟨adj,part⟩)
      · refine .inr ⟨eq,?_⟩
        rcases Sym2.eq_iff.mp eq with ⟨q,r⟩ | ⟨q,r⟩
        · simpa only [q,r] using part
        · simpa only [q,r] using part.symm
  change J.incident S + N.card ≤ I.card + (if a ∈ U ∨ b ∈ U then 1 else 0) ∧ _
  by_cases hit : a ∈ U ∨ b ∈ U
  · rw [if_pos hit]
    have bound := le (insert s(a,b) I) (fun _ he => (casesK he).elim Finset.mem_insert_of_mem
      (fun eq => Finset.mem_insert.mpr (.inl eq.1))) (fun _ he => Finset.mem_insert_of_mem (extras he))
    have nonempty : N.Nonempty := hit.elim (fun h => ⟨a,Finset.mem_filter.mpr ⟨h,va⟩⟩)
      (fun h => ⟨b,Finset.mem_filter.mpr ⟨h,vb⟩⟩)
    exact ⟨bound.trans (Finset.card_insert_le _ _),by simpa [hit] using Finset.card_pos.mpr nonempty⟩
  · rw [if_neg hit]
    exact ⟨by simpa using le I (fun _ he => (casesK he).resolve_right (fun q => hit q.2)) extras,by simp [hit]⟩

include F in
/-- In a five-connected graph, restore a degree-five split-off at nonadjacent
neighbours a,b. Failure of bilightness in the split-off and the heavy-pair
exclusion in the original graph give a positive two-sided fragment, containing
exactly one neighbour of v, and that neighbour is one of the prescribed ends. -/
theorem SplitOff.lowShore (five : KConnected 5 G) (noHeavy : NoSeparatedHeavy G)
    (va : G.graph.Adj v a) (vb : G.graph.Adj v b) (ab : a ≠ b) (bad : ¬J.Bilight) :
    ∃ U V : Finset (Fin G.n), 2 ≤ U.card ∧ 2 ≤ V.card ∧ G.Separated U V ∧
      (G.boundary U).card = 5 ∧ v ∈ G.boundary U ∧ density G U = 1 ∧
      ((a ∈ U ∧ b ∈ G.boundary U ∧ ∀ w ∈ U, G.graph.Adj v w → w = a) ∨
       (b ∈ U ∧ a ∈ G.boundary U ∧ ∀ w ∈ U, G.graph.Adj v w → w = b)) := by
  classical
  unfold Bilight IsBilight at bad
  push_neg at bad
  obtain ⟨A,B,ha,hb,sep,sa,sb,pa,pb,_⟩ := bad
  have shore (S T : Finset (Fin J.n)) (hs : S.Nonempty) (ht : T.Nonempty) (sep : J.Separated S T)
      (small : (J.boundary S).card ≤ 4) (pos : 4*S.card < J.incident S) :
      let U := S.image F.f
      2 ≤ U.card ∧ (G.boundary U).card = 5 ∧ v ∈ G.boundary U ∧ 1 ≤ density G U ∧
      (density G U ≤ 1 →
      ((a ∈ U ∧ b ∈ G.boundary U ∧ ∀ w ∈ U, G.graph.Adj v w → w = a) ∨
       (b ∈ U ∧ a ∈ G.boundary U ∧ ∀ w ∈ U, G.graph.Adj v w → w = b))) := by
    let U := S.image F.f
    let N := U.filter (G.graph.Adj v)
    let c := if a ∈ U ∨ b ∈ U then 1 else 0
    have sz : U.card = S.card := Finset.card_image_of_injective _ F.inj
    have bd := F.bound hs ht five sep small
    have xv : v ∈ G.boundary U := bd ▸ Finset.mem_insert_self _ _
    have bdSize : (G.boundary U).card = 5 := by
      apply Nat.le_antisymm _ (five.2 _ _ (hs.image _) (ht.image _) (F.sep sep))
      rw [bd]
      exact (Finset.card_insert_le _ _).trans (by have := Finset.card_image_le (s := J.boundary S) (f := F.f); omega)
    obtain ⟨count,lb⟩ := F.count S va vb
    change J.incident S + N.card ≤ G.incident U + c at count
    change c ≤ N.card at lb
    have inc : 1 ≤ density G U := by unfold density; rw [sz]; omega
    refine ⟨sz ▸ two_of_positive S hs small pos,bdSize,xv,inc,?_⟩
    intro low
    change density G U ≤ 1 at low
    unfold density at low
    rw [sz] at low
    have eq : N.card = c := by omega
    obtain ⟨_,w,hw,wv⟩ := (mem_vertexBoundary _ _ _).mp xv
    have wn : w ∈ N := Finset.mem_filter.mpr ⟨hw,wv.symm⟩
    have positive := Finset.card_pos.mpr ⟨w,wn⟩
    have hit : a ∈ U ∨ b ∈ U := by by_contra no; rw [show c = 0 from if_neg no] at eq; omega
    have one : N.card = 1 := by simpa [c,hit] using eq
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp one
    have only {r} (hr : r ∈ U) (vr : G.graph.Adj v r) : r = z :=
      Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨hr,vr⟩)
    have other {r s : Fin G.n} (hr : r ∈ U) (vr : G.graph.Adj v r) (vs : G.graph.Adj v s)
        (ne : r ≠ s) (same : s(r,s) = s(a,b)) : s ∈ G.boundary U := by
      obtain ⟨i,hi,fi⟩ := Finset.mem_image.mp hr
      obtain ⟨j,fj⟩ := F.onto s vs.ne.symm
      have out : j ∉ S := fun h => ne ((only hr vr).trans
        (only (fj ▸ Finset.mem_image_of_mem F.f h) vs).symm)
      have ij : J.graph.Adj i j := (F.adj _ _).mpr (.inr (by rwa [fi,fj]))
      exact bd ▸ Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨j,(mem_vertexBoundary _ _ _).mpr ⟨out,i,hi,ij⟩,fj⟩)
    rcases hit with h | h
    · exact .inl ⟨h,other h va vb ab rfl,fun k hk e => (only hk e).trans (only h va).symm⟩
    · exact .inr ⟨h,other h vb va ab.symm Sym2.eq_swap,fun k hk e => (only hk e).trans (only h vb).symm⟩
  obtain ⟨ca,ba,va',da,ua⟩ := shore A B ha hb sep sa pa
  have flip : J.Separated B A := ⟨sep.1.symm,fun _ hx _ hy e => sep.2 _ hy _ hx e.symm⟩
  obtain ⟨cb,bb,vb',db,ub⟩ := shore B A hb ha flip sb pb
  by_cases low : density G (A.image F.f) ≤ 1
  · exact ⟨_,_,ca,cb,F.sep sep,ba,va',by omega,ua low⟩
  have low' : density G (B.image F.f) ≤ 1 := by
    by_contra high
    have ha' := ha.image F.f
    have hb' := hb.image F.f
    exact noHeavy (A.image F.f) (B.image F.f) ⟨ha',ba,_,hb',F.sep sep⟩ ⟨hb',bb,_,ha',F.sep flip⟩ (F.sep sep)
      (by omega) (by omega)
  exact ⟨_,_,cb,ca,F.sep flip,bb,vb',by omega,ub low'⟩


theorem few_at_nonedge {v a b : Fin G.n} (deg : G.deg v = 5)
    (va : G.graph.Adj v a) (vb : G.graph.Adj v b) (ab : a ≠ b) (miss : ¬ G.graph.Adj a b) :
    G.trianglesOn v a ≤ 3 := by
  classical
  let N := G.graph.neighborFinset v
  let T := Finset.univ.filter (fun w => G.graph.Adj v w ∧ G.graph.Adj a w)
  have sub : T ⊆ N \ {a,b} := by
    intro w hw
    obtain ⟨vw,aw⟩ := (Finset.mem_filter.mp hw).2
    exact Finset.mem_sdiff.mpr ⟨(G.graph.mem_neighborFinset v _).mpr vw,by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl|rfl)
      · exact aw.ne rfl
      · exact miss aw⟩
  have sub' : ({a,b} : Finset _) ⊆ N := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (G.graph.mem_neighborFinset v _).mpr va
    · exact (G.graph.mem_neighborFinset v _).mpr vb
  have num := Finset.card_sdiff_add_card_eq_card sub'
  have sz : N.card = 5 := deg
  simp [ab] at num
  change T.card ≤ 3
  have := Finset.card_le_card sub
  omega

/-- The first reduction at degree five. Splitting off two nonadjacent
neighbours in a minimum counterexample produces a density-one fragment of
exactly two vertices. The unique neighbour of v in that fragment is one
of the split ends; the other end belongs to its actual boundary. -/
theorem splitOffPair (minimal : MinBad 7 G) (five : KConnected 5 G)
    (noHeavy : NoSeparatedHeavy G) {v a b : Fin G.n} (deg : G.deg v = 5)
    (va : G.graph.Adj v a) (vb : G.graph.Adj v b) (ab : a ≠ b) (miss : ¬G.graph.Adj a b) :
    ∃ U : Finset (Fin G.n), U.card = 2 ∧ (G.boundary U).card = 5 ∧
      v ∈ G.boundary U ∧ density G U = 1 ∧
      ((a ∈ U ∧ b ∈ G.boundary U ∧ ∀ w ∈ U, G.graph.Adj v w → w = a) ∨
       (b ∈ U ∧ a ∈ G.boundary U ∧ ∀ w ∈ U, G.graph.Adj v w → w = b)) := by
  classical
  let D : Finset (Fin G.n) := {v}
  let W := Dᶜ
  have away {w} (vw : G.graph.Adj v w) : w ∈ W := by simpa [W,D] using vw.ne.symm
  have bd {w} (vw : G.graph.Adj v w) : w ∈ G.boundary D :=
    (mem_vertexBoundary _ _ _).mpr ⟨by simpa [D] using vw.ne.symm,v,by simp [D],vw⟩
  obtain ⟨H,e,order,count,minor,adj⟩ := BilightGlobal.fillMissingEdgeLabelled W D disjoint_compl_right
    (fun i hi j hj => by
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      subst j
      exact .refl hi) (away va) (away vb) (bd va) (bd vb) ab miss
  have size : W.card + 1 = G.n := by
    simpa [W,D] using Finset.card_compl_add_card D
  have inc : G.incident D = 5 := (BilightGlobal.incident_singleton_eq v).trans deg
  have removed := BilightGlobal.restriction_count (G := G) D
  have bad : ¬H.Bilight := by
    intro light
    have dense := minimal.1.2.2.1
    have n := five.1
    change (BilightGlobal.restriction G W).edges + G.incident D = G.edges at removed
    exact minimal.2 H (.inl (by omega)) ⟨by omega,light,by omega,
      fun m => minimal.1.2.2.2 (m.trans minor)⟩
  let F : SplitOff G H v a b :=
    { f := fun i => (e i).val
      inj := Subtype.val_injective.comp e.injective
      avoids := fun i h => (Finset.mem_compl.mp (e i).property) (Finset.mem_singleton.mpr h)
      onto := fun w hw => by
        obtain ⟨i,hi⟩ := e.surjective ⟨w,by simpa [W,D] using hw⟩
        exact ⟨i,congrArg Subtype.val hi⟩
      adj := adj }
  obtain ⟨U,V,cu,cv,sep,bound,hv,den,ends⟩ := F.lowShore five noHeavy va vb ab bad
  refine ⟨U,?_,bound,hv,den,ends⟩
  rcases ends with ⟨hu,_,uniq⟩ | ⟨hu,_,uniq⟩
  · exact unique_forces_pair minimal five cu cv sep bound hv hu va uniq (few_at_nonedge deg va vb ab miss)
  · exact unique_forces_pair minimal five cu cv sep bound hv hu vb uniq
      (few_at_nonedge deg vb va ab.symm (fun e => miss e.symm))

end C21.Graph.DegreeFive
