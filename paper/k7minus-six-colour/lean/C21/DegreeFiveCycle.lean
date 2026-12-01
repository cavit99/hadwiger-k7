import C21.SplitOff
import C21.CliqueCut

/-! Two successive density-one fragments at a degree-five vertex. -/

namespace C21.Graph.DegreeFive

open FragmentEnd LocalRooted RootedSeparation SixConnectivity

variable {G : Graph}

/-- The open pair a,c has common neighbourhood R of order three. Its only
other external neighbours are v at a and b at c. -/
structure PairFrame (G : Graph) (a c v b : Fin G.n) where
  R : Finset (Fin G.n)
  card : R.card = 3
  distinct : a ≠ c ∧ v ≠ b ∧ a ≠ v ∧ a ≠ b ∧ c ≠ v ∧ c ≠ b
  free : ∀ r ∈ R, r ≠ a ∧ r ≠ c ∧ r ≠ v ∧ r ≠ b
  atA : ∀ w, G.graph.Adj a w ↔ w = c ∨ w = v ∨ w ∈ R
  atC : ∀ w, G.graph.Adj c w ↔ w = a ∨ w = b ∨ w ∈ R

private theorem frame_of_pair (five : KConnected 5 G) {U : Finset (Fin G.n)}
    (size : U.card = 2) (bound : (G.boundary U).card = 5) {v a b : Fin G.n}
    (hv : v ∈ G.boundary U) (ha : a ∈ U) (hb : b ∈ G.boundary U)
    (vb : v ≠ b) (ab : ¬G.graph.Adj a b)
    (unique : ∀ w ∈ U, G.graph.Adj v w → w = a) :
    ∃ c ∈ U, Nonempty (PairFrame G a c v b) := by
  classical
  have pair : ∃ c, a ≠ c ∧ U = {a,c} := by
    obtain ⟨s,t,ne,rfl⟩ := Finset.card_eq_two.mp size
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact ⟨t,ne,rfl⟩
    · have eq := Finset.mem_singleton.mp h
      subst t
      exact ⟨s,ne.symm,Finset.pair_comm _ _⟩
  obtain ⟨c,ac,pair⟩ := pair
  have hc : c ∈ U := pair ▸ (by simp)
  let S := G.boundary U
  have outside {r} (hr : r ∈ S) : r ≠ a ∧ r ≠ c := by
    have out := ((mem_vertexBoundary _ _ _).mp hr).1
    exact ⟨fun h => out (h ▸ ha),fun h => out (h ▸ hc)⟩
  let R := S \ {v,b}
  have sub : ({v,b} : Finset _) ⊆ S := by simpa only [Finset.insert_subset_iff,
    Finset.singleton_subset_iff] using And.intro hv hb
  have card : R.card = 3 := by
    have eq := Finset.card_sdiff_add_card_eq_card sub
    have two : ({v,b} : Finset _).card = 2 := by simp [vb]
    change R.card + _ = S.card at eq
    change S.card = 5 at bound
    omega
  have free {r} (hr : r ∈ R) : r ≠ a ∧ r ≠ c ∧ r ≠ v ∧ r ≠ b := by
    obtain ⟨rs,miss⟩ := Finset.mem_sdiff.mp hr
    have ex : r ≠ v ∧ r ≠ b := by simpa using miss
    exact ⟨(outside rs).1,(outside rs).2,ex⟩
  have vc : ¬ G.graph.Adj c v := fun h => ac (unique c hc h.symm).symm
  have exactN {s t r : Fin G.n} (st : s ≠ t) (hs : s ∈ U) (pair' : U = {s,t})
      (hr : r ∈ S) (absent : ¬ G.graph.Adj s r) :
      G.graph.neighborFinset s = insert t (S.erase r) := by
    have upper : G.graph.neighborFinset s ⊆ insert t (S.erase r) := by
      intro w hw
      have sw := (G.graph.mem_neighborFinset _ _).mp hw
      by_cases wU : w ∈ U
      · rcases Finset.mem_insert.mp (pair' ▸ wU) with eq | mem
        · exact (sw.ne eq.symm).elim
        · exact Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp mem))
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun eq => absent (eq ▸ sw),(mem_vertexBoundary _ _ _).mpr ⟨wU,s,hs,sw⟩⟩)
    have top := Finset.card_insert_le t (S.erase r)
    have erase := Finset.card_erase_add_one hr
    have sb : S.card = 5 := bound
    have lower : 5 ≤ (G.graph.neighborFinset s).card := degree_of_connected five s
    exact Finset.eq_of_subset_of_card_le upper (by omega)
  have na := exactN ac ha pair hb ab
  have nc := exactN ac.symm hc (pair.trans (Finset.pair_comm _ _)) hv vc
  have setN {i j k l : Fin G.n} (eq : G.graph.neighborFinset i = insert j (S.erase k))
      (hs : l ∈ S) (kl : k ≠ l) (R' : R = S \ {l,k}) (w : Fin G.n) :
      G.graph.Adj i w ↔ w = j ∨ w = l ∨ w ∈ R := by
    rw [← G.graph.mem_neighborFinset,eq,R']
    simp only [Finset.mem_insert,Finset.mem_erase,Finset.mem_sdiff,Finset.mem_singleton]
    by_cases wl : w = l
    · subst w; simp [hs,kl.symm]
    · tauto
  refine ⟨c,hc,⟨⟨R,card,⟨ac,vb,(outside hv).1.symm,(outside hb).1.symm,
    (outside hv).2.symm,(outside hb).2.symm⟩,fun _ => free,setN na hv vb.symm rfl,?_⟩⟩⟩
  exact setN nc hb vb (by rw [Finset.pair_comm b v])

private theorem codegree {a c v b : Fin G.n} (F : PairFrame G a c v b) : G.trianglesOn a c = 3 := by
  classical
  have eq : Finset.univ.filter (fun w => G.graph.Adj a w ∧ G.graph.Adj c w) = F.R := by
    ext w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,F.atA,F.atC]
    obtain ⟨ac,vb,av,ab,cv,cb⟩ := F.distinct
    constructor
    · rintro ⟨rfl|rfl|hr,h⟩
      · exact h.resolve_left ac.symm |>.resolve_left cb
      · exact h.resolve_left av.symm |>.resolve_left vb
      · exact hr
    · exact fun hr => ⟨.inr (.inr hr),.inr (.inr hr)⟩
  exact (congrArg Finset.card eq).trans F.card

/-- Starting with one two-vertex shore, contract its internal edge and lift a
low shore. Both private neighbours belong to the lifted shore. Its unique
contact at a forces it to have size two, giving the other side of the cycle. -/
private theorem secondPair (minimal : MinBad 7 G) (five : KConnected 5 G)
    (noHeavy : NoSeparatedHeavy G) {a c v b : Fin G.n} (F : PairFrame G a c v b)
    (va : G.graph.Adj v a) (few : G.trianglesOn a v ≤ 3) : Nonempty (PairFrame G v b a c) := by
  obtain ⟨ac,vb,av,ab,cv,cb⟩ := F.distinct
  have eac := (F.atA c).mpr (.inl rfl)
  obtain ⟨U,V,sa,sb,sep,bd,ha,hc,_,miss⟩ := contractionLowShore minimal five noHeavy eac
    (by rw [codegree F])
  have au := ((mem_vertexBoundary _ _ _).mp ha)
  have cu := ((mem_vertexBoundary _ _ _).mp hc)
  have outside (w : Fin G.n) (hw : w ∈ U) : w ∉ F.R :=
    fun hr => miss w hw ((F.atA w).mpr (.inr (.inr hr))) ((F.atC w).mpr (.inr (.inr hr)))
  have unique {w} (hw : w ∈ U) (aw : G.graph.Adj a w) : w = v := by
    rcases (F.atA w).mp aw with rfl | h | hr
    · exact (cu.1 hw).elim
    · exact h
    · exact (outside w hw hr).elim
  have uniqueC {w} (hw : w ∈ U) (cw : G.graph.Adj c w) : w = b := by
    rcases (F.atC w).mp cw with rfl | h | hr
    · exact (au.1 hw).elim
    · exact h
    · exact (outside w hw hr).elim
  obtain ⟨i,hi,ia⟩ := au.2
  obtain ⟨j,hj,jc⟩ := cu.2
  have hv := unique hi ia.symm ▸ hi
  have hb := uniqueC hj jc.symm ▸ hj
  have size := unique_forces_pair minimal five sa sb sep bd ha hv va.symm (fun _ => unique) few
  have inside : ({v,b} : Finset _) ⊆ U := Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hb)
  have pair : {v,b} = U := Finset.eq_of_subset_of_card_le inside (by simp [size,vb])
  have vc : ¬G.graph.Adj v c := fun h =>
    ((F.atC _).mp h.symm).elim av.symm (fun q => q.elim vb (fun hr => (F.free _ hr).2.2.1 rfl))
  obtain ⟨s,hs,hE⟩ := frame_of_pair five size bd ha hv hc ac vc (fun _ => unique)
  rcases Finset.mem_insert.mp (pair.symm ▸ hs) with eq | h
  · obtain ⟨E⟩ := hE
    exact (E.distinct.1 eq.symm).elim
  · exact (Finset.mem_singleton.mp h) ▸ hE

/-- Two adjacent vertices a,c with identical exterior triple R and private
neighbours v,b need two members of R on each open shore of any five-cut
containing all four vertices and having both open shores of size at least two.
If a shore has just one such member r, deleting r from that shore removes
both a and c from its boundary and hence produces a cut of order at most four. -/
private theorem frameCutImpossible (five : KConnected 5 G) {a c v b}
    (F : PairFrame G a c v b) (E : PairFrame G v b a c) (P : FiveCut G)
    (size : ∀ i, 2 ≤ (P.openSide i).card)
    (aS : a ∈ rootSet P.roots) (vS : v ∈ rootSet P.roots) : False := by
  classical
  let S := rootSet P.roots
  change a ∈ S at aS
  change v ∈ S at vS
  have pos (i : Bool) : (P.openSide i).Nonempty := Finset.card_pos.mp (by have := size i; omega)
  have boundary (i : Bool) : G.boundary (P.openSide i) = S :=
    Finset.eq_of_subset_of_card_le (cutSide P i).boundary (by
      change (rootSet P.roots).card ≤ _
      rw [roots_card]
      exact five.2 _ _ (pos i) (pos (!i)) (opposite_separated P i))
  have outside {z} (hz : z ∈ S) (i : Bool) : z ∉ P.openSide i :=
    fun h => Finset.disjoint_left.mp (cutSide P i).disjoint h hz
  have partner {s t h k : Fin G.n} (M : PairFrame G s t h k)
      (ss : s ∈ S) (hs : h ∈ S) : t ∈ S := by
    change t ∈ rootSet P.roots
    rw [← P.labels,mem_part]
    cases ht : P.region t with
    | separator => rfl
    | shore j =>
      have tm : t ∈ P.openSide j := (mem_part _ _ _).mpr ht
      obtain ⟨_,w,hw,ws⟩ := (mem_vertexBoundary _ _ _).mp ((boundary (!j)).symm ▸ ss)
      have apart := opposite_separated P j
      rcases (M.atA w).mp ws.symm with rfl | rfl | hr
      · exact (Finset.disjoint_left.mp apart.1 tm hw).elim
      · exact (outside hs _ hw).elim
      · exact (apart.2 t tm w hw ((M.atC w).mpr (.inr (.inr hr)))).elim
  have cS := partner F aS vS
  have bS := partner E vS aS
  have two (j : Bool) : 2 ≤ (F.R ∩ P.openSide j).card := by
    let W := P.openSide j
    let N := F.R ∩ W
    have shA {w} (hw : w ∈ W) (aw : G.graph.Adj a w) : w ∈ N := by
      rcases (F.atA w).mp aw with rfl | rfl | hr
      · exact (outside cS _ hw).elim
      · exact (outside vS _ hw).elim
      · exact Finset.mem_inter.mpr ⟨hr,hw⟩
    have shC {w} (hw : w ∈ W) (cw : G.graph.Adj c w) : w ∈ N := by
      rcases (F.atC w).mp cw with rfl | rfl | hr
      · exact (outside aS _ hw).elim
      · exact (outside bS _ hw).elim
      · exact Finset.mem_inter.mpr ⟨hr,hw⟩
    obtain ⟨_,r,hr,ra⟩ := (mem_vertexBoundary _ _ _).mp ((boundary j).symm ▸ aS)
    have inside := shA hr ra.symm
    by_contra few
    have one : N.card = 1 := by
      change ¬2 ≤ N.card at few
      have p := Finset.card_pos.mpr ⟨r,inside⟩
      omega
    obtain ⟨t,eq⟩ := Finset.card_eq_one.mp one
    have same {w} (hw : w ∈ N) : w = r := (Finset.mem_singleton.mp (eq ▸ hw)).trans
      (Finset.mem_singleton.mp (eq ▸ inside)).symm
    let L := W.erase r
    have nonempty : L.Nonempty := Finset.card_pos.mp (by
      have remove : (W.erase r).card + 1 = W.card := Finset.card_erase_add_one hr
      have := size j
      change 0 < (W.erase r).card
      change 2 ≤ W.card at this
      omega)
    have sep := opposite_separated P j
    have lower := five.2 L _ nonempty (pos (!j)) ⟨sep.1.mono_left (Finset.erase_subset _ _),
      fun u hu => sep.2 u (Finset.mem_of_mem_erase hu)⟩
    have sub : G.boundary L ⊆ insert r ((S.erase a).erase c) := by
      intro z hz
      obtain ⟨out,u,hu,uz⟩ := (mem_vertexBoundary _ _ _).mp hz
      rcases eq_or_ne z r with eqr | nr
      · exact Finset.mem_insert.mpr (.inl eqr)
      have s : z ∈ S := (boundary j) ▸ (mem_vertexBoundary _ _ _).mpr
        ⟨fun zw => out (Finset.mem_erase.mpr ⟨nr,zw⟩),u,Finset.mem_of_mem_erase hu,uz⟩
      obtain ⟨ur,uw⟩ := Finset.mem_erase.mp hu
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun zc => ur (same (shC uw (zc ▸ uz.symm))),Finset.mem_erase.mpr
          ⟨fun za => ur (same (shA uw (za ▸ uz.symm))),s⟩⟩)
    have ac := F.distinct.1
    have del₁ := Finset.card_erase_add_one aS
    have del₂ := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ac.symm,cS⟩ : c ∈ S.erase a)
    have cardS : S.card = 5 := roots_card _
    change (S.erase a).card + 1 = S.card at del₁
    have upper := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    omega
  have dis := ((opposite_separated P false).1).mono
    (Finset.inter_subset_right (s₁ := F.R)) (Finset.inter_subset_right (s₁ := F.R))
  change Disjoint (F.R ∩ P.openSide false) (F.R ∩ P.openSide true) at dis
  have sub : (F.R ∩ P.openSide false) ∪ (F.R ∩ P.openSide true) ⊆ F.R :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have upper := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,F.card] at upper
  have h := two false
  have k := two true
  omega

/-- The four-vertex configuration from the two successive contractions is
impossible. Contracting av encounters a five-cut with two vertices on each
side, regardless of how the two exterior triples intersect. -/
theorem cycleImpossible (minimal : MinBad 7 G) (five : KConnected 5 G)
    (noHeavy : NoSeparatedHeavy G) {a c v b}
    (F : PairFrame G a c v b) (E : PairFrame G v b a c) : False := by
  classical
  have av := (F.atA v).mpr (.inr (.inl rfl))
  have few : G.trianglesOn a v ≤ 3 := by
    let T := Finset.univ.filter (fun w => G.graph.Adj a w ∧ G.graph.Adj v w)
    have sub : T ⊆ F.R := by
      intro w hw
      obtain ⟨aw,vw⟩ := (Finset.mem_filter.mp hw).2
      rcases (F.atA w).mp aw with rfl | rfl | h
      · rcases (E.atA w).mp vw with q | q | h
        · exact (F.distinct.2.2.2.2.2 q).elim
        · exact (F.distinct.1 q.symm).elim
        · exact ((E.free _ h).2.2.2 rfl).elim
      · exact (vw.ne rfl).elim
      · exact h
    exact (Finset.card_le_card sub).trans_eq F.card
  obtain ⟨U,V,su,sv,sep,bd,ha,hv,_⟩ := contractionLowShore minimal five noHeavy av few
  obtain ⟨Q,l,s,r⟩ := realize_separated U V (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) sep bd
  obtain ⟨P,eq⟩ := label_five_cut Q (s ▸ bd)
  have part (i : Region) : P.toCut.part i = Q.part i := congrArg (fun J : Cut G => J.part i) eq
  apply frameCutImpossible five F E P
  · intro i
    change 2 ≤ (P.toCut.part (.shore i)).card
    rw [part]
    cases i with
    | false => rwa [l]
    | true => exact sv.trans (Finset.card_le_card r)
  · rw [← P.labels,part,s]; exact ha
  · rw [← P.labels,part,s]; exact hv

/-- Lemma 6.3. In a five-connected minimum counterexample, exclusion of two
disjoint anticomplete heavy five-fragments rules out degree five. -/
theorem minDegreeSix (minimal : MinBad 7 G) (five : KConnected 5 G)
    (noHeavy : NoSeparatedHeavy G) (v : Fin G.n) : 6 ≤ G.deg v := by
  by_contra low
  have lower := degree_of_connected five v
  have deg : G.deg v = 5 := by omega
  obtain ⟨a,b,va,vb,ab,miss⟩ := BilightGlobal.cliqueNeighbourhood minimal five v deg
  obtain ⟨U,size,bd,hv,_,ends⟩ := splitOffPair minimal five noHeavy deg va vb ab miss
  have impossible {a b : Fin G.n} (va : G.graph.Adj v a) (vb : G.graph.Adj v b)
      (ab : a ≠ b) (miss : ¬G.graph.Adj a b) (ha : a ∈ U) (hb : b ∈ G.boundary U)
      (unique : ∀ w ∈ U, G.graph.Adj v w → w = a) : False := by
    obtain ⟨c,_,⟨F⟩⟩ := frame_of_pair five size bd hv ha hb vb.ne miss unique
    have few := few_at_nonedge deg va vb ab miss
    have symm : G.trianglesOn a v = G.trianglesOn v a := by
      unfold trianglesOn
      congr 1
      ext w
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact and_comm
    obtain ⟨E⟩ := secondPair minimal five noHeavy F va (symm ▸ few)
    exact cycleImpossible minimal five noHeavy F E
  rcases ends with ⟨ha,hb,u⟩ | ⟨hb,ha,u⟩
  · exact impossible va vb ab miss ha hb u
  · exact impossible vb va ab.symm (fun h => miss h.symm) hb ha u

end C21.Graph.DegreeFive
