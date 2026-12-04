module

public import Paper2.ExtKNTW18Leaps.RegionLocalization
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section9

@[expose] public section


open Set List Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18
namespace Paper2.ExtKNTW18Leaps

variable {V E : Type} {G : Graph V E}

private theorem three_rim_ends_append {A B : List V} {a b c z : V}
    (h : [a,b,c] <+ A) (hz : z ∈ B) : [a,b,c,z] <+ A ++ B :=
  h.append (List.singleton_sublist.mpr hz)

private theorem extend_clean_rim_path {P W : Graph V E} {u v x z : V} {L : List V}
    (hP : IsGraphPathWithEnds G P u v) (hW : IsGraphPathWithEnds G W x z) (hx : x ∈ V(P))
    (hWmeet : V(W) ∩ V(P) ⊆ {x}) (hPcl : V(P) ∩ {w | w ∈ L} ⊆ {u,v})
    (hWcl : V(W) ∩ {w | w ∈ L} ⊆ {z}) (hv : x ≠ v) :
    ∃ N, IsGraphPathWithEnds G N u z ∧ V(N) ⊆ V(P) ∪ V(W) ∧
      V(N) ∩ {w | w ∈ L} ⊆ {u,z} := by
  obtain ⟨T, R, hT, _, hTp, hRp, _, hTR, _⟩ := hP.exists_split_at hx
  let N := subgraphUnion G T W
  have hTW : V(T) ∩ V(W) = {x} :=
    subset_antisymm (fun w h => hWmeet ⟨h.2,hT.vertexSet_mono h.1⟩)
      (singleton_subset_iff.mpr ⟨hTp.right_mem,hW.left_mem⟩)
  refine ⟨N, (hTp.mono hP.le).subgraphUnion hW hTW,
    union_subset_union hT.vertexSet_mono Subset.rfl, ?_⟩
  rintro w ⟨(hw | hw), hl⟩
  · have hc := hPcl ⟨hT.vertexSet_mono hw,hl⟩
    rcases hc with h | h
    · exact Or.inl h
    · have hmem : v ∈ ({x} : Set V) := hTR ▸ (⟨h ▸ hw,hRp.right_mem⟩ : v ∈ V(T) ∩ V(R))
      exact (hv hmem.symm).elim
  · exact Or.inr (hWcl ⟨hw,hl⟩)

/-- A strip cross with all four ends on one bordering bump can be
replaced by a cross with three ends there if its interior can reach
another rim vertex off the bump. The new fourth foot is the given exit. -/
private theorem RimCross.three_contacts_of_four_via_exit {A B : List V} (C : RimCross G (A ++ B))
    (hRim : (A ++ B).Nodup) (hA : [C.a,C.b,C.c,C.d] <+ A)
    {W : Graph V E} {u z : V} (hW : IsGraphPathWithEnds G W u z)
    (hu : u ∈ V(C.P) ∪ V(C.Q)) (hz : z ∈ B)
    (hWcl : V(W) ∩ {x | x ∈ A ++ B} ⊆ {z}) :
    ∃ D : RimCross G (A ++ B), [D.a,D.b,D.c] <+ A ∧ D.d = z := by
  have hzA : z ∉ A := fun h => (List.nodup_append.mp hRim).2.2 z h z hz rfl
  have hzC : z ∉ V(C.P) ∪ V(C.Q) := by
    rintro (hzP | hzQ)
    · have he := C.cleanP ⟨hzP,List.mem_append_right _ hz⟩
      exact hzA (hA.subset (he.elim (fun e : z = C.a => by simp [e]) (fun e : z = C.c => by simp [e])))
    · have he := C.cleanQ ⟨hzQ,List.mem_append_right _ hz⟩
      exact hzA (hA.subset (he.elim (fun e : z = C.b => by simp [e]) (fun e : z = C.d => by simp [e])))
  obtain ⟨z', hZ, x, hx, J, hJ, hJp⟩ :=
    hW.symm.exists_isFromToPathWithEnds (X := ({z} : Set V)) (Y := V(C.P) ∪ V(C.Q)) (mem_singleton _) hu
  have he : z' = z := hZ
  subst z'
  have hxz : x ≠ z := fun h => hzC (h ▸ hx)
  have hJcl : V(J) ∩ {w | w ∈ A ++ B} ⊆ {z} :=
    fun _ h => hWcl ⟨hJ.vertexSet_mono h.1,h.2⟩
  have hxRim : x ∉ A ++ B := fun h => hxz (hJcl ⟨hJp.1.right_mem,h⟩)
  have hJmeet {w : V} (hw : w ∈ V(J)) (h : w ∈ V(C.P) ∪ V(C.Q)) : w = x :=
    hJp.eq_right_of_mem_Y hw h
  rcases hx with hx | hx
  · have hJa : V(J) ∩ V(C.P) ⊆ {x} := fun _ h => hJmeet h.1 (Or.inl h.2)
    have hJd : Disjoint V(J) V(C.Q) := Set.disjoint_left.mpr fun _ h hq =>
      Set.disjoint_left.mp C.disjoint hx ((hJmeet h (Or.inr hq)) ▸ hq)
    have hxa : x ≠ C.a := fun e => hxRim (List.mem_append_left _ (hA.subset (by simp [e])))
    obtain ⟨N,hN,hNV,hNc⟩ := extend_clean_rim_path C.pathP.symm hJp.1.symm hx hJa
      (by simpa only [pair_comm] using C.cleanP) hJcl hxa
    have ht := (List.Sublist.cons _ (List.Sublist.refl [C.b,C.c,C.d])).trans hA
    exact ⟨⟨C.Q,N,C.b,C.c,C.d,z,C.pathQ,hN,
      (C.disjoint.symm.union_right hJd.symm).mono_right hNV,
      three_rim_ends_append ht hz,C.cleanQ,hNc⟩,ht,rfl⟩
  · have hJa : V(J) ∩ V(C.Q) ⊆ {x} := fun _ h => hJmeet h.1 (Or.inr h.2)
    have hJd : Disjoint V(J) V(C.P) := Set.disjoint_left.mpr fun _ h hp =>
      Set.disjoint_left.mp C.disjoint ((hJmeet h (Or.inl hp)) ▸ hp) hx
    have hxd : x ≠ C.d := fun e => hxRim (List.mem_append_left _ (hA.subset (by simp [e])))
    obtain ⟨N,hN,hNV,hNc⟩ := extend_clean_rim_path C.pathQ hJp.1.symm hx hJa C.cleanQ hJcl hxd
    have ht := (List.prefix_append [C.a,C.b,C.c] [C.d]).sublist.trans hA
    exact ⟨⟨C.P,N,C.a,C.b,C.c,z,C.pathP,hN,
      (C.disjoint.union_right hJd.symm).mono_right hNV,
      three_rim_ends_append ht hz,C.cleanP,hNc⟩,ht,rfl⟩


/-- Two distinct entries of a list occur in one of their two orders. -/
theorem pair_sublist_or_swap {B : List V} {z d : V} (hz : z ∈ B) (hd : d ∈ B)
    (hne : z ≠ d) : [z,d] <+ B ∨ [d,z] <+ B := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hz
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hd
  have hi' : i ≠ j := fun h => hne (hi.symm.trans (h ▸ hj))
  have pair_sub {m n : Fin B.length} (hmn : m < n) : [B.get m,B.get n] <+ B := by
    apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
    let f : Fin 2 → Fin B.length := ![m,n]
    have hf : StrictMono f := by
      intro a b hab
      have hab' : a.val < b.val := hab
      have ha : a = 0 := Fin.ext (by have := b.isLt; simp only [Fin.val_zero]; omega)
      have hb : b = 1 := Fin.ext (by have := b.isLt; change b.val = 1; omega)
      subst a b
      exact hmn
    exact ⟨OrderEmbedding.ofStrictMono f hf, fun a => by fin_cases a <;> rfl⟩
  rcases lt_or_gt_of_ne hi' with h | h
  · exact Or.inl (hi ▸ hj ▸ pair_sub h)
  · exact Or.inr (hi ▸ hj ▸ pair_sub h)

/-- An exterior exit from the chord in a three-contact cross gives
two contacts on each side of the rim block or the joining path of
a tripod. The join avoids both paths except at its two ends. -/
private theorem RimCross.two_contacts_or_tripod_via_exit {A B : List V} (C : RimCross G (A ++ B))
    (hRim : (A ++ B).Nodup) (hA : [C.a,C.b,C.c] <+ A) (hd : C.d ∈ B)
    {W : Graph V E} {u z : V} (hW : IsGraphPathWithEnds G W u z)
    (hu : u ∈ V(C.P)) (hz : z ∈ B) (hWcl : V(W) ∩ {x | x ∈ A ++ B} ⊆ {z}) :
    (∃ D : RimCross G (A ++ B), [D.a,D.b] <+ A ∧ [D.c,D.d] <+ B) ∨
      ∃ J x y, IsGraphPathWithEnds G J x y ∧
        V(J) ∩ V(C.P) = {x} ∧ V(J) ∩ V(C.Q) = {y} ∧
        x ≠ C.a ∧ x ≠ C.c ∧ y ≠ C.b ∧
        (V(J) ∩ {w | w ∈ A ++ B} ⊆ {y}) := by
  have avoid {t : V} (ht : t ∈ A) (hw : t ∈ V(W)) : False := by
    have e := hWcl ⟨hw,List.mem_append_left _ ht⟩
    exact (List.nodup_append.mp hRim).2.2 t ht z hz e
  have ha := hA.subset (show C.a ∈ [C.a,C.b,C.c] from by simp)
  have hb := hA.subset (show C.b ∈ [C.a,C.b,C.c] from by simp)
  have hc := hA.subset (show C.c ∈ [C.a,C.b,C.c] from by simp)
  by_cases hWq : Disjoint V(W) V(C.Q)
  · have hzd : z ≠ C.d := fun e => Set.disjoint_left.mp hWq hW.right_mem (e.symm ▸ C.pathQ.right_mem)
    have hzP : z ∉ V(C.P) := fun h => by
      have e := C.cleanP ⟨h,List.mem_append_right _ hz⟩
      exact e.elim (fun e => avoid ha (e ▸ hW.right_mem)) (fun e => avoid hc (e ▸ hW.right_mem))
    obtain ⟨w, hw, x, hx, J, hJ, hJp⟩ := hW.symm.exists_isFromToPathWithEnds
      (X := ({z} : Set V)) (Y := V(C.P)) (mem_singleton _) hu
    have ew : w = z := hw
    subst w
    have hJcl : V(J) ∩ {w | w ∈ A ++ B} ⊆ {z} :=
      fun _ h => hWcl ⟨hJ.vertexSet_mono h.1,h.2⟩
    have hJp' : V(J) ∩ V(C.P) ⊆ {x} := hJp.2.2.subset
    have hJq : Disjoint V(J) V(C.Q) := hWq.mono_left hJ.vertexSet_mono
    have hxa : x ≠ C.a := fun e => avoid ha (e ▸ hJ.vertexSet_mono hJp.1.right_mem)
    have hxc : x ≠ C.c := fun e => avoid hc (e ▸ hJ.vertexSet_mono hJp.1.right_mem)
    rcases pair_sublist_or_swap hz hd hzd with hz | hz
    · obtain ⟨N,hN,hNV,hNc⟩ := extend_clean_rim_path C.pathP hJp.1.symm hx hJp' C.cleanP hJcl hxc
      have hbd := (List.prefix_append [C.a,C.b] [C.c]).sublist.trans hA
      exact Or.inl ⟨⟨N,C.Q,C.a,C.b,z,C.d,hN,C.pathQ,
        (C.disjoint.union_left hJq).mono_left hNV,hbd.append hz,hNc,C.cleanQ⟩,hbd,hz⟩
    · obtain ⟨N,hN,hNV,hNc⟩ := extend_clean_rim_path C.pathP.symm hJp.1.symm hx hJp'
        (by simpa only [pair_comm] using C.cleanP) hJcl hxa
      have hdc := ((List.Sublist.refl [C.b,C.c]).cons C.a).trans hA
      exact Or.inl ⟨⟨C.Q,N,C.b,C.c,C.d,z,C.pathQ,hN,
        (C.disjoint.union_left hJq).mono_left hNV |>.symm,hdc.append hz,C.cleanQ,hNc⟩,hdc,hz⟩
  · obtain ⟨y,hy,K,L,hK,_,hK',hL',_,hKL,_,hKQ⟩ :=
      hW.exists_first_split_at_mem (Set.not_disjoint_iff_nonempty_inter.mp hWq)
    obtain ⟨w,hw,x,hx,J,hJ,hJp⟩ :=
      hK'.symm.exists_isFromToPathWithEnds (X := ({y} : Set V)) (Y := V(C.P)) (mem_singleton _) hu
    have he : w = y := hw
    subst w
    have hJK := hJ.trans hK
    have hJy : y ∈ V(J) := hJp.1.left_mem
    have hJQ : V(J) ∩ V(C.Q) = {y} := subset_antisymm
      (fun v hv => by
        by_contra hn
        exact Set.disjoint_left.mp hKQ ⟨hJ.vertexSet_mono hv.1,hn⟩ hv.2)
      (singleton_subset_iff.mpr ⟨hJy,hy.2⟩)
    refine Or.inr ⟨J,x,y,(hJp.1.mono hW.le).symm,hJp.2.2,hJQ,?_,?_,?_,?_⟩
    · exact fun e => avoid ha (e ▸ hJK.vertexSet_mono hJp.1.right_mem)
    · exact fun e => avoid hc (e ▸ hJK.vertexSet_mono hJp.1.right_mem)
    · exact fun e => avoid hb (e ▸ hy.1)
    · intro v hv
      have hvz : v = z := hWcl ⟨hJK.vertexSet_mono hv.1,hv.2⟩
      exact hKL ▸ (⟨hJ.vertexSet_mono hv.1,hvz.symm ▸ hL'.right_mem⟩ : v ∈ V(K) ∩ V(L))


/-- Stability supplies an exit to the remainder of the rim from a
cross path with two nonadjacent ends on a single bordering bump. -/
private theorem RimCross.exit_of_stable_border {I B : List V} (C : RimCross G (I ++ B))
    {H : Graph V E} {X Y : Set V} {n : ℕ} (R : OrderedLinkage H X Y n) (hle : G ≤ H)
    (hframe : ∀ x ∈ V(G), x ∈ R.frame ↔ x ∈ I ++ B)
    (hlink : ∀ e x y, H.IsLink e x y → x ∈ V(G) → x ∉ R.frame → G.IsLink e x y)
    (hclass : ∀ x ∈ I, ∀ y ∈ I, R.SameClass x y)
    (hstable : V(H) \ R.frame ⊆ R.StableOutside)
    (hne : C.a ≠ C.c) (hchord : ¬ G.Adj C.a C.c) :
    ∃ W : Graph V E, ∃ u z : V, IsGraphPathWithEnds G W u z ∧ u ∈ V(C.P) ∧
      z ∈ B ∧ V(W) ∩ {x | x ∈ I ++ B} ⊆ {z} := by
  obtain ⟨hP,W,hWs,hWV,_⟩ := C.pathP
  have interior {a c : V} (U : GraphWalk C.P a c) (hUs : U.IsSimple)
      (hac : a ≠ c) (hacEdge : ¬ C.P.Adj a c) : ∃ x ∈ U.support, x ≠ a ∧ x ≠ c := by
    cases U with
    | nil _ => exact (hac rfl).elim
    | cons he U =>
      rename_i x e
      refine ⟨x,List.mem_cons_of_mem _ U.start_mem_support, ?_, ?_⟩
      · exact fun h => (List.nodup_cons.mp hUs).1 (h ▸ U.start_mem_support)
      · exact fun h => hacEdge ⟨e,h ▸ he⟩
  have hex : ∃ x, x ∈ V(C.P) ∧ x ∉ R.frame := by
    obtain ⟨x,hx,hxa,hxc⟩ := interior W hWs hne (fun ⟨e,he⟩ => hchord ⟨e,he.mono hP⟩)
    have hPx : x ∈ V(C.P) := hWV ▸ (show x ∈ {v | v ∈ W.support} from hx)
    exact ⟨x,hPx,fun hf => (C.cleanP ⟨hPx,(hframe x (hP.vertexSet_mono hPx)).mp hf⟩).elim hxa hxc⟩
  obtain ⟨u,hu,huF⟩ := hex
  have huG := hP.vertexSet_mono hu
  obtain ⟨p,q,hp,hq,hd⟩ := hstable ⟨hle.vertexSet_mono huG,huF⟩
  have lift {a b : V} (U : GraphWalk H a b) (ha : a ∈ V(G))
      (hU : ∀ x ∈ U.support, x ∉ R.frame) : ∃ W : GraphWalk G a b, W.support = U.support := by
    induction U with
    | nil _ => exact ⟨.nil ha, rfl⟩
    | @cons a c b e he U ih =>
      have he' := hlink e a c he ha (hU a (List.mem_cons_self))
      obtain ⟨U', hU'⟩ := ih he'.right_mem (fun x hx => hU x (List.mem_cons_of_mem _ hx))
      exact ⟨.cons he' U', congrArg (List.cons a) hU'⟩
  have attach {z : V} (hz : R.Attaches u z) :
      ∃ W : GraphWalk G u z, ∀ v ∈ W.support, v ∈ R.frame → v = z := by
    obtain ⟨_,y,U,hUc,e,he⟩ := hz
    obtain ⟨U', hU'⟩ := lift U huG hUc
    have he' := hlink e y z he (U'.mem_vertexSet_of_mem_support U'.end_mem_support) (hUc y U.end_mem_support)
    refine ⟨U'.append (.cons he' (.nil he'.right_mem)), fun x hx hf => ?_⟩
    rcases (GraphWalk.mem_support_append U' _).mp hx with h | h
    · exact (hUc x (hU' ▸ h) hf).elim
    · change x ∈ [y,z] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h
      · exact (hUc y U.end_mem_support (h ▸ hf)).elim
      · exact h
  obtain ⟨U,hU⟩ := attach hp
  obtain ⟨W,hW⟩ := attach hq
  have hz : ∃ z ∈ B, ∃ D : GraphWalk G u z, ∀ v ∈ D.support, v ∈ R.frame → v = z := by
    rcases List.mem_append.mp ((hframe p (U.mem_vertexSet_of_mem_support U.end_mem_support)).mp hp.1) with hpi | hpb
    · rcases List.mem_append.mp ((hframe q (W.mem_vertexSet_of_mem_support W.end_mem_support)).mp hq.1) with hqi | hqb
      · exact (hd (hclass p hpi q hqi)).elim
      · exact ⟨q,hqb,W,hW⟩
    · exact ⟨p,hpb,U,hU⟩
  obtain ⟨z,hz,D,hD⟩ := hz
  obtain ⟨P,hPath,hPV,_⟩ := exists_isGraphPathWithEnds_of_walk D
  exact ⟨P,u,z,hPath,hu,hz,fun v hv =>
    hD v (hPV hv.1) ((hframe v (hPath.le.vertexSet_mono hv.1)).mpr hv.2)⟩


/-- With stable rim attachments and no chords across the bordering
bump, a cross with at least three contacts on that bump yields a cross
with two contacts on the bump, or a three-contact cross and a tripod
join. The join meets the rim only at its second path's exit, if at all. -/
private theorem RimCross.two_contacts_or_tripod_of_border_exits {I B : List V} (C : RimCross G (I ++ B))
    (exit : ∀ D : RimCross G (I ++ B), D.a ≠ D.c → ¬ G.Adj D.a D.c →
      [D.a,D.b,D.c] <+ I →
      ∃ W : Graph V E, ∃ u z : V, IsGraphPathWithEnds G W u z ∧ u ∈ V(D.P) ∧
        z ∈ B ∧ V(W) ∩ {x | x ∈ I ++ B} ⊆ {z})
    (hchord : ∀ a b c : V, [a,b,c] <+ I → ¬ G.Adj a c)
    (hRim : (I ++ B).Nodup)
    (hcount : 3 ≤ ((V(C.P) ∪ V(C.Q)) ∩ {x | x ∈ I}).ncard) :
    (∃ D : RimCross G (I ++ B), [D.a,D.b] <+ I ∧ [D.c,D.d] <+ B) ∨
      ∃ D : RimCross G (I ++ B), [D.a,D.b,D.c] <+ I ∧ D.d ∈ B ∧
        ∃ J x y, IsGraphPathWithEnds G J x y ∧
          V(J) ∩ V(D.P) = {x} ∧ V(J) ∩ V(D.Q) = {y} ∧
          x ≠ D.a ∧ x ≠ D.c ∧ y ≠ D.b ∧ (V(J) ∩ {w | w ∈ I ++ B} ⊆ {y}) := by
  classical
  have distinct (D : RimCross G (I ++ B)) : D.a ≠ D.c := fun e =>
    (List.nodup_cons.mp (hRim.sublist D.ordered)).1 (by simp [e])
  have reduce (D : RimCross G (I ++ B)) (hD : [D.a,D.b,D.c] <+ I) (hb : D.d ∈ B) :
      (∃ E : RimCross G (I ++ B), [E.a,E.b] <+ I ∧ [E.c,E.d] <+ B) ∨
        ∃ J x y, IsGraphPathWithEnds G J x y ∧
          V(J) ∩ V(D.P) = {x} ∧ V(J) ∩ V(D.Q) = {y} ∧
          x ≠ D.a ∧ x ≠ D.c ∧ y ≠ D.b ∧ (V(J) ∩ {w | w ∈ I ++ B} ⊆ {y}) := by
    obtain ⟨W,u,z,hW,hu,hz,hWcl⟩ := exit D (distinct D) (hchord _ _ _ hD) hD
    exact D.two_contacts_or_tripod_via_exit hRim hD hb hW hu hz hWcl
  obtain ⟨L,M,he,hL,hM⟩ := List.sublist_append_iff.mp C.ordered
  have hlen : 3 ≤ L.length := by
    have hsub : ((V(C.P) ∪ V(C.Q)) ∩ {x | x ∈ I}) ⊆ {x | x ∈ L} := by
      rintro x ⟨(hP | hQ),hx⟩
      · have he' := C.cleanP ⟨hP,List.mem_append_left _ hx⟩
        have hm : x ∈ [C.a,C.b,C.c,C.d] := he'.elim (fun e : x = C.a => by simp [e])
          (fun e : x = C.c => by simp [e])
        rw [he] at hm
        exact (List.mem_append.mp hm).resolve_right (fun h => (List.nodup_append.mp hRim).2.2 _ hx _ (hM.subset h) rfl)
      · have he' := C.cleanQ ⟨hQ,List.mem_append_left _ hx⟩
        have hm : x ∈ [C.a,C.b,C.c,C.d] := he'.elim (fun e : x = C.b => by simp [e])
          (fun e : x = C.d => by simp [e])
        rw [he] at hm
        exact (List.mem_append.mp hm).resolve_right (fun h => (List.nodup_append.mp hRim).2.2 _ hx _ (hM.subset h) rfl)
    have he' : ({x | x ∈ L} : Set V) = ↑L.toFinset := by ext x; simp
    have hcard : ({x | x ∈ L} : Set V).ncard = L.length := by
      rw [he', Set.ncard_coe_finset, List.toFinset_card_of_nodup]
      exact hL.nodup (List.nodup_append.mp hRim).1
    exact hcard ▸ hcount.trans (Set.ncard_le_ncard hsub (he'.symm ▸ L.toFinset.finite_toSet))
  have done (D : RimCross G (I ++ B)) (hD : [D.a,D.b,D.c] <+ I) (hDb : D.d ∈ B) :
      (∃ E : RimCross G (I ++ B), [E.a,E.b] <+ I ∧ [E.c,E.d] <+ B) ∨
        ∃ E : RimCross G (I ++ B), [E.a,E.b,E.c] <+ I ∧ E.d ∈ B ∧
          ∃ J x y, IsGraphPathWithEnds G J x y ∧
            V(J) ∩ V(E.P) = {x} ∧ V(J) ∩ V(E.Q) = {y} ∧
            x ≠ E.a ∧ x ≠ E.c ∧ y ≠ E.b ∧ (V(J) ∩ {w | w ∈ I ++ B} ⊆ {y}) :=
    (reduce D hD hDb).imp_right (fun h => ⟨D,hD,hDb,h⟩)
  rcases L with _ | ⟨a,L⟩
  · simp at hlen
  rcases L with _ | ⟨b,L⟩
  · simp at hlen
  rcases L with _ | ⟨c,L⟩
  · simp at hlen
  rcases L with _ | ⟨d,L⟩
  · have hh : C.a = a ∧ C.b = b ∧ C.c = c ∧ [C.d] = M := by
      simpa only [List.cons_append,List.nil_append,List.cons.injEq] using he
    rcases hh with ⟨rfl,rfl,rfl,rfl⟩
    exact done C hL (hM.subset (List.mem_cons_self))
  · have hh : C.a = a ∧ C.b = b ∧ C.c = c ∧ C.d = d ∧ L = [] ∧ M = [] := by
      simpa only [List.cons_append,List.cons.injEq,List.nil_eq,List.append_eq_nil_iff] using he
    rcases hh with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h₃ := (List.prefix_append [C.a,C.b,C.c] [C.d]).sublist.trans hL
    obtain ⟨W,u,z,hW,hu,hz,hWcl⟩ := exit C (distinct C) (hchord _ _ _ h₃) h₃
    obtain ⟨D,hD,he⟩ := C.three_contacts_of_four_via_exit hRim hL hW (Or.inl hu) hz hWcl
    exact done D hD (he.symm ▸ hz)


/-- The stable rerouting hypotheses on the strip itself reduce a
high-contact cross to two contacts on each rim block or a tripod.
The rim lists the chosen linkage path first. The tripod retains
three contacts on that path, one contact on the remaining rim and
a joining path clean off the two cross paths. -/
theorem RimCross.two_contacts_or_tripod_of_stable_high_contact
    {X Y : Set V} {n : ℕ} (R : OrderedLinkage G X Y n) (i : Fin n) {B : List V}
    (C : RimCross G (List.ofFn (R.vertex i) ++ B))
    (hframe : R.frame = {x | x ∈ List.ofFn (R.vertex i) ++ B})
    (hstable : V(G) \ R.frame ⊆ R.StableOutside)
    (hchord : ∀ p q, G.Adj (R.vertex i p) (R.vertex i q) →
      p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1)
    (hRim : (List.ofFn (R.vertex i) ++ B).Nodup)
    (hcount : 3 ≤ ((V(C.P) ∪ V(C.Q)) ∩ range (R.vertex i)).ncard) :
    (∃ D : RimCross G (List.ofFn (R.vertex i) ++ B),
      [D.a,D.b] <+ List.ofFn (R.vertex i) ∧ [D.c,D.d] <+ B) ∨
      ∃ D : RimCross G (List.ofFn (R.vertex i) ++ B),
        [D.a,D.b,D.c] <+ List.ofFn (R.vertex i) ∧ D.d ∈ B ∧
        ∃ J x y, IsGraphPathWithEnds G J x y ∧
          V(J) ∩ V(D.P) = {x} ∧ V(J) ∩ V(D.Q) = {y} ∧
          x ≠ D.a ∧ x ≠ D.c ∧ y ≠ D.b ∧
          (V(J) ∩ {w | w ∈ List.ofFn (R.vertex i) ++ B} ⊆ {y}) := by
  have he : ({x | x ∈ List.ofFn (R.vertex i)} : Set V) = range (R.vertex i) :=
    Set.ext fun _ => List.mem_ofFn
  refine C.two_contacts_or_tripod_of_border_exits (fun D hd ha _ =>
    D.exit_of_stable_border R le_rfl (fun x _ => by rw [hframe]; rfl) (fun _ _ _ h _ _ => h)
      (fun x hx y hy => Or.inr ⟨i,he ▸ hx,he ▸ hy⟩) hstable hd ha)
    ?_ hRim (he.symm ▸ hcount)
  intro a b c hI hac
  obtain ⟨f,hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hI
  let j (t : Fin 3) : Fin (R.length i + 1) := Fin.cast (List.length_ofFn (f := R.vertex i)) (f t)
  have compute (t : Fin 3) : (List.ofFn (R.vertex i)).get (f t) = R.vertex i (j t) := by
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    rfl
  have hx : a = R.vertex i (j 0) := (hf 0).trans (compute 0)
  have hy : c = R.vertex i (j 2) := (hf 2).trans (compute 2)
  have hp : (j 0).val < (j 1).val := f.strictMono (by decide : (0 : Fin 3) < 1)
  have hq : (j 1).val < (j 2).val := f.strictMono (by decide : (1 : Fin 3) < 2)
  have h := (hchord (j 0) (j 2) (hx ▸ hy ▸ hac)).2
  omega

/-- Global transaction stability supplies the exits used in the
high-contact reduction when the strip retains its interior edges. -/
theorem RimCross.two_contacts_or_tripod_of_closed_strip {I B : List V} (C : RimCross G (I ++ B))
    {H : Graph V E} {X Y : Set V} {n : ℕ} (R : OrderedLinkage H X Y n) (hle : G ≤ H)
    (hframe : ∀ x ∈ V(G), x ∈ R.frame ↔ x ∈ I ++ B)
    (hlink : ∀ e x y, H.IsLink e x y → x ∈ V(G) \ {v | v ∈ I ++ B} → G.IsLink e x y)
    (hclass : ∀ x ∈ I, ∀ y ∈ I, R.SameClass x y)
    (hstable : V(H) \ R.frame ⊆ R.StableOutside)
    (hchord : ∀ a b c : V, [a,b,c] <+ I → ¬ G.Adj a c)
    (hRim : (I ++ B).Nodup)
    (hcount : 3 ≤ ((V(C.P) ∪ V(C.Q)) ∩ {x | x ∈ I}).ncard) :
    (∃ D : RimCross G (I ++ B), [D.a,D.b] <+ I ∧ [D.c,D.d] <+ B) ∨
      ∃ D : RimCross G (I ++ B), [D.a,D.b,D.c] <+ I ∧ D.d ∈ B ∧
        ∃ J x y, IsGraphPathWithEnds G J x y ∧
          V(J) ∩ V(D.P) = {x} ∧ V(J) ∩ V(D.Q) = {y} ∧
          x ≠ D.a ∧ x ≠ D.c ∧ y ≠ D.b ∧
          (V(J) ∩ {w | w ∈ I ++ B} ⊆ {y}) :=
  C.two_contacts_or_tripod_of_border_exits (fun D hd ha _ =>
    D.exit_of_stable_border R hle hframe
      (fun e x y h hx hn => hlink e x y h ⟨hx, fun hx' => hn ((hframe x hx).mpr hx')⟩)
      hclass hstable hd ha) hchord hRim hcount

end Paper2.ExtKNTW18Leaps
