module

public import Paper2.ExtHT2018.PatchSociety

/-! Read a patch cross as a marked cyclic order on its host circuit. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph GraphMinor Set

variable {V : Type} {G : SimpleGraph V}

/-- Four feet read from a circuit's vertex list retain their cyclic order
when the same circuit is started at the first foot. -/
theorem cyclicFour_of_cross_on_cycle_walk {r a b c d : V} (p : G.Walk r r)
    (hp : p.IsCycle) (P : G.Walk a c) (Q : G.Walk b d)
    (h : HP25.IsCrossing G p.support.dropLast P Q) : CyclicFour p.toSubgraph a b c d := by
  classical
  obtain ⟨⟨i,j,k,l,hij,hjk,hkl,ha,hb,hc,hd⟩,_,_,_⟩ := h
  have get {n : ℕ} {z : V} (h : p.support.dropLast[n]? = some z) :
      n < p.length ∧ p.getVert n = z := by
    obtain ⟨hn,he⟩ := List.getElem?_eq_some_iff.mp h
    refine ⟨by simpa [Walk.length_support] using hn,?_⟩
    simpa only [List.getElem_dropLast,Walk.support_getElem_eq_getVert] using he
  have hai := get ha
  have hbj := get hb
  have hck := get hc
  have hdl := get hd
  have hm : a ∈ p.support := hai.2 ▸ p.getVert_mem_support i
  let S := p.takeUntil a hm
  let T := p.dropUntil a hm
  let R := p.rotate a hm
  have hSbound : S.length ≤ p.length - 1 := by
    by_cases he : a = r
    · subst a
      simp [S]
    · exact Nat.le_pred_of_lt (p.length_takeUntil_lt_length hm he)
  have hS : S.length = i := hp.getVert_injOn' hSbound (Nat.le_pred_of_lt hai.1)
    ((p.getVert_length_takeUntil hm).trans hai.2.symm)
  have hsum : S.length + T.length = p.length := by rw [← Walk.length_append,p.take_spec]
  have hT : T.length = p.length - i := by omega
  have hR : R.length = p.length := p.length_rotate a hm
  have shift {n : ℕ} (hn : i ≤ n) (hn' : n < p.length) : R.getVert (n-i) = p.getVert n := by
    have hlt : n-i < T.length := by omega
    change (T.append S).getVert (n-i) = p.getVert n
    rw [Walk.getVert_append,ite_eq_left hlt]
    conv_rhs => rw [← p.take_spec hm,Walk.getVert_append,show (p.takeUntil a hm).length = i from hS,
      ite_eq_right (not_lt_of_ge hn)]
  have hi : j-i < R.length := by omega
  have hj : k-i < R.length := by omega
  have hk : l-i < R.length := by omega
  exact ⟨R,hp.rotate hm,p.toSubgraph_rotate hm,⟨j-i,hi⟩,⟨k-i,hj⟩,⟨l-i,hk⟩,
    by change 0 < j-i; omega,by change j-i < k-i; omega,by change k-i < l-i; omega,
    (shift hij.le hbj.1).trans hbj.2,(shift (hij.trans hjk).le hck.1).trans hck.2,
    (shift (hij.trans (hjk.trans hkl)).le hdl.1).trans hdl.2⟩

/-- Read the same marked order inside a containing subgraph. -/
theorem CyclicFour.comap_inclusion {C S : G.Subgraph} {a b c d : V}
    (h : CyclicFour C a b c d) (hCS : C ≤ S)
    (ha : a ∈ S.verts) (hb : b ∈ S.verts) (hc : c ∈ S.verts) (hd : d ∈ S.verts) :
    CyclicFour (C.comap S.hom) (⟨a,ha⟩ : S.verts) ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ := by
  obtain ⟨p,hp,hC,i,j,k,hi,hij,hjk,hib,hjc,hkd⟩ := h
  let incl : p.toSubgraph.coe →g S.coe := Subgraph.inclusion (hC.symm ▸ hCS)
  let q := p.mapToSubgraph.map incl
  have he : q.map S.hom = p :=
    (Walk.map_map incl S.hom p.mapToSubgraph).trans p.map_mapToSubgraph_hom
  have hq : q.IsCycle := Walk.IsCycle.of_map (he.symm ▸ hp)
  have hlen : q.length = p.length := (Walk.length_map S.hom q).symm.trans (congrArg Walk.length he)
  have hM : q.toSubgraph.map S.hom = C := (Walk.toSubgraph_map S.hom q).symm.trans
    ((congrArg (fun w : G.Walk a a => w.toSubgraph) he).trans hC)
  have hQ : q.toSubgraph = C.comap S.hom := by
    refine le_antisymm ((Subgraph.map_le_iff_le_comap _ _ _).mp hM.le) ⟨?_,?_⟩
    · intro z hz
      have hz' : z.val ∈ C.verts := hz
      obtain ⟨w,hw,he⟩ := (show z.val ∈ (q.toSubgraph.map S.hom).verts from hM.symm ▸ hz')
      exact (Subtype.ext he) ▸ hw
    · intro z w hzw
      have hzw' : C.Adj z.val w.val := hzw.2
      obtain ⟨u,v,huv,hu,hv⟩ := (show (q.toSubgraph.map S.hom).Adj z.val w.val from hM.symm ▸ hzw')
      exact (Subtype.ext hu) ▸ (Subtype.ext hv) ▸ huv
  have get {n : ℕ} {t : S.verts} (h : p.getVert n = t.val) : q.getVert n = t := by
    apply Subtype.ext
    exact ((Walk.getVert_map S.hom q n).symm.trans (congrArg (fun w : G.Walk a a => w.getVert n) he)).trans h
  exact ⟨q,hq,hQ,⟨i.val,hlen.symm ▸ i.isLt⟩,⟨j.val,hlen.symm ▸ j.isLt⟩,
    ⟨k.val,hlen.symm ▸ k.isLt⟩,hi,hij,hjk,get hib,get hjc,get hkd⟩

/-- Choose the orientation and start of each circuit before reading a
crossed patch. -/
theorem locallyPlanar_or_assigned_cross_on_chosen_cycles [Finite V]
    {S : G.Subgraph} {D : Disks G} (hG : WeaklyFourConnected G)
    (assign : {B : G.Subgraph // IsBridge S B} → G.Subgraph)
    (hAssign : ∀ B, assign B ∈ D ∧ B.val.verts ∩ S.verts ⊆ (assign B).verts)
    (rim : ∀ C : D, Σ r : V, {p : G.Walk r r // p.IsCycle ∧ p.toSubgraph = C.val})
    (hExterior : ∀ C ∈ D, 1 < (S.verts \ C.verts).ncard) :
    LocallyPlanar S D ∨ ∃ C : D,
      HP25.IsCrossed (bridgePatch assign C.val).spanningCoe (rim C).2.val.support.dropLast := by
  classical
  by_cases hL : LocallyPlanar S D
  · exact Or.inl hL
  · apply Or.inr
    by_contra h
    apply hL
    refine ⟨assign,hAssign,fun C hC => ?_⟩
    let E : D := ⟨C,hC⟩
    let K := bridgePatch assign C
    let p := (rim E).2.val
    have hp : p.IsCycle ∧ p.toSubgraph = C := (rim E).2.property
    have hCK : C ≤ K := le_sup_left
    obtain ⟨hT,hTV,hTE⟩ := cycleList_of_cycle_walk p hp.1 (hp.2.symm ▸ hCK)
    rw [hp.2] at hTV hTE
    have hm : ∀ y ∈ p.support.dropLast, y ∈ K.verts := fun y hy => hCK.1 (hTV ▸ hy)
    exact (boundsUnboundedFace_or_cross_of_weaklyFourConnected hCK hG
      (fun _ hz _ hh => bridgePatch_owns_interior assign (fun B => (hAssign B).2) hz hh)
      ((hExterior C hC).trans_le (Set.ncard_le_ncard
        (outside_bridgePatch assign (fun B => (hAssign B).2)))) hT hm hTV hTE).resolve_right
      (fun hh => h ⟨E,hh⟩)

end Paper2.Surfaces.HegdeThomas
