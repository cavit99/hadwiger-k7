module

public import Paper2.ExtHT2018.RimArcs
public import Paper2.ExtHT2018.TriangleRim
public import Paper2.ExtHT2018.FreeCrossOrder
import GraphMinor.HP25.CrossTools

/-! Read an alternating order using either orientation of a chosen rim. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set GraphMinor

variable {V : Type} [Finite V] {G K : SimpleGraph V} {C : G.Subgraph}

private theorem IsCircuit.cycle_eq_of_snd_eq (hC : IsCircuit C) {a : V}
    (p q : G.Walk a a) (hp : p.IsCycle) (hq : q.IsCycle)
    (hpC : p.toSubgraph = C) (hqC : q.toSubgraph = C) (hfirst : p.snd = q.snd) : p = q := by
  have hp₁ : C.Adj a p.snd := hpC ▸ p.toSubgraph_adj_snd hp.not_nil
  have hp₂ : C.Adj a p.penultimate := hpC ▸ (p.toSubgraph_adj_penultimate hp.not_nil).symm
  have hq₂ : C.Adj a q.penultimate := hqC ▸ (q.toSubgraph_adj_penultimate hq.not_nil).symm
  obtain ⟨b,c,hbc,h⟩ := exists_two_disk_neighbours hC a hp₁.fst_mem
  have hlast : p.penultimate = q.penultimate := by
    rcases (h p.snd).mp hp₁ with hb | hc
    · have hpb := ((h p.penultimate).mp hp₂).resolve_left (fun e => hp.snd_ne_penultimate (hb.trans e.symm))
      have hqb := ((h q.penultimate).mp hq₂).resolve_left (fun e => hq.snd_ne_penultimate (hfirst.symm.trans (hb.trans e.symm)))
      exact hpb.trans hqb.symm
    · have hpc := ((h p.penultimate).mp hp₂).resolve_right (fun e => hp.snd_ne_penultimate (hc.trans e.symm))
      have hqc := ((h q.penultimate).mp hq₂).resolve_right (fun e => hq.snd_ne_penultimate (hfirst.symm.trans (hc.trans e.symm)))
      exact hpc.trans hqc.symm
  have sub {w : G.Walk a a} (hw : w.IsCycle) (hwC : w.toSubgraph = C) : w.dropLast.toSubgraph ≤ C := by
    calc
      _ ≤ (w.dropLast.append (w.adj_penultimate hw.not_nil).toWalk).toSubgraph := by
        rw [Walk.toSubgraph_append]
        exact le_sup_left
      _ = C := by rw [← Walk.concat_eq_append,Walk.concat_dropLast,hwC]
  have hpS : p.dropLast.snd = p.snd := Walk.getVert_dropLast (by have := hp.three_le_length; omega)
  have hqS : q.dropLast.snd = q.snd := Walk.getVert_dropLast (by have := hq.three_le_length; omega)
  have subcopy {u v v' : V} (w : G.Walk u v) (e : v = v') :
      (w.copy rfl e).toSubgraph = w.toSubgraph := by subst v'; rfl
  have he : p.dropLast.copy rfl hlast = q.dropLast :=
    hC.eq_path_of_snd_eq (by simpa using hp.isPath_dropLast) hq.isPath_dropLast
      (by rw [subcopy]; exact sub hp hpC) (sub hq hqC)
      (by simpa using hpS.trans (hfirst.trans hqS.symm))
  have hl := congrArg Walk.length he
  simp only [Walk.length_copy,Walk.length_dropLast] at hl
  have hlen : p.length = q.length := by
    have := hp.three_le_length
    have := hq.three_le_length
    omega
  refine Walk.ext_getVert_le_length hlen (fun n hn => ?_)
  rcases hn.lt_or_eq with hlt | rfl
  · have h := congrArg (fun w : G.Walk a q.penultimate => w.getVert n) he
    rw [Walk.getVert_copy,Walk.getVert_dropLast hlt,Walk.getVert_dropLast (hlen ▸ hlt)] at h
    exact h
  · exact p.getVert_length.trans ((congrArg q.getVert hlen).trans q.getVert_length).symm

omit [Finite V] in
theorem support_dropLast_rotate [DecidableEq V] {r : V}
    (q : G.Walk r r) {a : V} (ha : a ∈ q.support) :
    q.support.dropLast ~r (q.rotate a ha).support.dropLast := by
  conv_lhs => rw [← q.take_spec ha]
  rw [Walk.rotate,Subdivision.support_dropLast_append,Subdivision.support_dropLast_append]
  exact List.isRotated_append

omit [Finite V] in
private theorem marked_cross_of_rotate {T : List V}
    (P : ∀ ⦃a b c d : V⦄, K.Walk a c → K.Walk b d → Prop)
    (shift : ∀ ⦃a b c d : V⦄ (p : K.Walk a c) (q : K.Walk b d), P p q → P q.reverse p) :
    ∀ n, (∃ (a b c d : V) (p : K.Walk a c) (q : K.Walk b d), HP25.IsCrossing K (T.rotate n) p q ∧ P p q) →
    ∃ (a b c d : V) (p : K.Walk a c) (q : K.Walk b d), HP25.IsCrossing K T p q ∧ P p q := by
  have one {x : V} {t : List V}
      (h : ∃ (a b c d : V) (p : K.Walk a c) (q : K.Walk b d), HP25.IsCrossing K (t ++ [x]) p q ∧ P p q) :
      ∃ (a b c d : V) (p : K.Walk a c) (q : K.Walk b d), HP25.IsCrossing K (x :: t) p q ∧ P p q := by
    obtain ⟨a,b,c,d,p,q,⟨⟨i,j,k,l,hij,hjk,hkl,ha,hb,hc,hd⟩,hp,hq,hdis⟩,hp'⟩ := h
    have hmem : ∀ y, y ∈ t ++ [x] ↔ y ∈ x :: t := fun y => by simp [or_comm]
    rw [HP25.isTPath_congr hmem] at hp hq
    have hl : l ≤ t.length := by
      have := (List.getElem?_eq_some_iff.mp hd).1
      simp at this
      omega
    have get {m : ℕ} {y : V} (hm : m < t.length) (hy : (t ++ [x])[m]? = some y) :
        (x :: t)[m+1]? = some y := by
      rw [List.getElem?_append_left hm] at hy
      simpa using hy
    rcases hl.lt_or_eq with hl | rfl
    · exact ⟨a,b,c,d,p,q,⟨⟨i+1,j+1,k+1,l+1,by omega,by omega,by omega,
        get (by omega) ha,get (by omega) hb,get (by omega) hc,get hl hd⟩,hp,hq,hdis⟩,hp'⟩
    · have he : d = x := by
        rw [List.getElem?_append_right le_rfl] at hd
        simpa using hd.symm
      subst d
      refine ⟨x,a,b,c,q.reverse,p,⟨⟨0,i+1,j+1,k+1,by omega,by omega,by omega,
        rfl,get (by omega) ha,get (by omega) hb,get (by omega) hc⟩,hq.reverse,hp,?_⟩,shift p q hp'⟩
      rw [Walk.support_reverse]
      exact List.disjoint_reverse_left.mpr hdis.symm
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    apply ih
    rw [← List.rotate_rotate] at h
    cases hT : T.rotate n with
    | nil => rw [hT] at h; simpa using h
    | cons x t =>
      rw [hT,List.rotate_cons_succ,List.rotate_zero] at h
      exact one h

/-- Read a marked cross on a prescribed traversal of its rim. The marking
is preserved when the legs are relabelled or reversed. -/
theorem CyclicFour.marked_cross_on_cycle {a b c d r : V}
    (h : CyclicFour C a b c d) (R : G.Walk r r) (hR : R.IsCycle) (hRC : R.toSubgraph = C)
    (p : K.Walk a c) (q : K.Walk b d) (hp : p.IsPath) (hq : q.IsPath)
    (hpC : ∀ t ∈ p.support, t ∈ C.verts → t = a ∨ t = c)
    (hqC : ∀ t ∈ q.support, t ∈ C.verts → t = b ∨ t = d)
    (hpq : p.support.Disjoint q.support)
    (marking : ∀ ⦃a b c d : V⦄, K.Walk a c → K.Walk b d → Prop)
    (shift : ∀ ⦃a b c d : V⦄ (p : K.Walk a c) (q : K.Walk b d), marking p q → marking q.reverse p)
    (flip : ∀ ⦃a b c d : V⦄ (p : K.Walk a c) (q : K.Walk b d), marking p q → marking p q.reverse)
    (hmark : marking p q) : ∃ (a b c d : V) (p : K.Walk a c) (q : K.Walk b d),
      HP25.IsCrossing K R.support.dropLast p q ∧ marking p q := by
  classical
  have hC : IsCircuit C := ⟨r,R,hR,hRC⟩
  have mark {x y z : V} {Q : G.Walk a a} (hQ : Q.IsCycle)
      (hQC : Q.toSubgraph = C) (i j k : Fin Q.length) (hi : 0 < i.val) (hij : i < j) (hjk : j < k)
      (hx : Q.getVert i.val = x) (hy : Q.getVert j.val = y) (hz : Q.getVert k.val = z)
      (P : K.Walk a y) (S : K.Walk x z) (hP : P.IsPath) (hS : S.IsPath)
      (hcP : ∀ t ∈ P.support, t ∈ C.verts → t = a ∨ t = y)
      (hcS : ∀ t ∈ S.support, t ∈ C.verts → t = x ∨ t = z) (hd : P.support.Disjoint S.support)
      (hf : marking P S) : ∃ (a b c d : V) (p : K.Walk a c) (q : K.Walk b d),
          HP25.IsCrossing K Q.support.dropLast p q ∧ marking p q := by
    have get (n : Fin Q.length) {u : V} (hu : Q.getVert n.val = u) :
        Q.support.dropLast[n.val]? = some u := by
      exact List.getElem?_eq_some_iff.mpr ⟨by simp [Walk.length_support],
        by simpa only [List.getElem_dropLast,Walk.support_getElem_eq_getVert] using hu⟩
    have hzero : 0 < Q.length := by have := hQ.three_le_length; omega
    have ha := get ⟨0,hzero⟩ Q.getVert_zero
    have hx' := get i hx
    have hy' := get j hy
    have hz' := get k hz
    have into {u : V} (hu : u ∈ Q.support.dropLast) : u ∈ C.verts :=
      hQC ▸ (Walk.mem_verts_toSubgraph Q).mpr (List.mem_of_mem_dropLast hu)
    have leg {u v : V} (W : K.Walk u v) (hW : W.IsPath)
        (hu : u ∈ Q.support.dropLast) (hv : v ∈ Q.support.dropLast)
        (hc : ∀ t ∈ W.support, t ∈ C.verts → t = u ∨ t = v) : HP25.IsTPath K Q.support.dropLast W :=
      ⟨hW,hu,hv,fun t ht htu htv =>
        let hn := fun hm => (hc t ht (into hm)).elim htu htv
        ⟨hn,hn⟩⟩
    exact ⟨a,x,y,z,P,S,⟨⟨0,i.val,j.val,k.val,hi,hij,hjk,ha,hx',hy',hz'⟩,
      leg P hP (List.mem_iff_getElem?.mpr ⟨_,ha⟩) (List.mem_iff_getElem?.mpr ⟨_,hy'⟩) hcP,
      leg S hS (List.mem_iff_getElem?.mpr ⟨_,hx'⟩) (List.mem_iff_getElem?.mpr ⟨_,hz'⟩) hcS,hd⟩,hf⟩
  obtain ⟨w,hw,hwC,i,j,k,hi,hij,hjk,hb,hc,hd⟩ := h
  have ha : a ∈ R.support := (Walk.mem_verts_toSubgraph R).mp
    (hRC.symm ▸ hwC ▸ (Walk.mem_verts_toSubgraph w).mpr w.start_mem_support)
  let Q := R.rotate a ha
  have hQ := hR.rotate ha
  have hQC : Q.toSubgraph = C := (R.toSubgraph_rotate ha).trans hRC
  have hfirst {W : G.Walk a a} (hW : W.IsCycle) (hWC : W.toSubgraph = C) :
      W.snd = Q.snd ∨ W.snd = Q.reverse.snd := by
    have h₁ : C.Adj a Q.snd := hQC ▸ Q.toSubgraph_adj_snd hQ.not_nil
    have hQr : Q.reverse.toSubgraph = C := Q.toSubgraph_reverse.trans hQC
    have h₂ : C.Adj a Q.reverse.snd := hQr ▸ Q.reverse.toSubgraph_adj_snd hQ.reverse.not_nil
    have h₃ : C.Adj a W.snd := hWC ▸ W.toSubgraph_adj_snd hW.not_nil
    have hne : Q.snd ≠ Q.reverse.snd := by simpa only [Walk.snd_reverse] using hQ.snd_ne_penultimate
    obtain ⟨u,v,_,hN⟩ := exists_two_disk_neighbours hC a h₁.fst_mem
    rcases (hN _).mp h₁ with hu | hv
    · have h₂v := ((hN _).mp h₂).resolve_left (fun e => hne (hu.trans e.symm))
      exact ((hN _).mp h₃).imp (fun e => e.trans hu.symm) (fun e => e.trans h₂v.symm)
    · have h₂u := ((hN _).mp h₂).resolve_right (fun e => hne (hv.trans e.symm))
      exact ((hN _).mp h₃).elim (fun e => Or.inr (e.trans h₂u.symm)) (fun e => Or.inl (e.trans hv.symm))
  obtain ⟨n,hn⟩ := support_dropLast_rotate R ha
  apply marked_cross_of_rotate marking shift n
  rw [hn]
  rcases hfirst hw hwC with he | he
  · have eq := hC.cycle_eq_of_snd_eq w Q hw hQ hwC hQC he
    subst w
    exact mark hQ hQC i j k hi hij hjk hb hc hd p q hp hq hpC hqC hpq hmark
  · have hQr := Q.toSubgraph_reverse.trans hQC
    have eq := hC.cycle_eq_of_snd_eq w Q.reverse hw hQ.reverse hwC hQr he
    have eq' : w.reverse = Q := (congrArg Walk.reverse eq).trans Q.reverse_reverse
    change ∃ (a b c d : V) (p : K.Walk a c) (q : K.Walk b d),
      HP25.IsCrossing K Q.support.dropLast p q ∧ marking p q
    rw [← eq']
    have hlen := w.length_reverse
    have hik₀ : 0 < i.val := hi
    have hij₀ : i.val < j.val := hij
    have hjk₀ : j.val < k.val := hjk
    have hk₀ : k.val < w.length := k.isLt
    have get (n : Fin w.length) : w.reverse.getVert (w.length - n.val) = w.getVert n.val := by
      rw [Walk.getVert_reverse,show w.length - (w.length - n.val) = n.val by have := n.isLt; omega]
    refine mark hw.reverse (w.toSubgraph_reverse.trans hwC)
      ⟨w.length-k.val,by have := k.isLt; omega⟩ ⟨w.length-j.val,by omega⟩
      ⟨w.length-i.val,by omega⟩ (Nat.sub_pos_of_lt k.isLt)
      (by change w.length-k.val < w.length-j.val; have := k.isLt; omega)
      (by change w.length-j.val < w.length-i.val; have := k.isLt; omega)
      ((get k).trans hd) ((get j).trans hc) ((get i).trans hb) p q.reverse hp hq.reverse hpC ?_ ?_ ?_
    · intro t ht hC'
      rw [Walk.support_reverse,List.mem_reverse] at ht
      exact (hqC t ht hC').symm
    · simpa only [Walk.support_reverse,List.disjoint_reverse_right] using hpq
    · exact flip p q hmark

/-- Transfer a free cross to the chosen traversal of a triangular face. -/
theorem CyclicFour.isFreeCrossed_on_cycle {a b c d r : V}
    (h : CyclicFour C a b c d) (R : G.Walk r r) (hR : R.IsCycle) (hRC : R.toSubgraph = C)
    (p : K.Walk a c) (q : K.Walk b d) (hp : p.IsPath) (hq : q.IsPath)
    (hpC : ∀ t ∈ p.support, t ∈ C.verts → t = a ∨ t = c)
    (hqC : ∀ t ∈ q.support, t ∈ C.verts → t = b ∨ t = d)
    (hpq : p.support.Disjoint q.support) {segments : Fin 3 → Set V}
    (hfree : FreeCrossFeet segments a c b d) : IsFreeCrossed K R.support.dropLast segments := by
  obtain ⟨a',b',c',d',P,Q,hPQ,hfeet⟩ := h.marked_cross_on_cycle R hR hRC p q hp hq hpC hqC hpq
    (fun a b c d _ _ => FreeCrossFeet segments a c b d)
    (fun _ _ _ _ _ _ hf => ⟨fun i => ⟨fun h => (hf.1 i).2 h.symm,(hf.1 i).1⟩,fun i => by
      obtain ⟨t,ht,ho⟩ := hf.2 i
      exact ⟨t,by simpa [or_comm,or_left_comm,or_assoc] using ht,ho⟩⟩)
    (fun _ _ _ _ _ _ hf => ⟨fun i => ⟨(hf.1 i).1,fun h => (hf.1 i).2 h.symm⟩,fun i => by
      obtain ⟨t,ht,ho⟩ := hf.2 i
      exact ⟨t,by simpa [or_comm,or_left_comm,or_assoc] using ht,ho⟩⟩) hfree
  exact ⟨a',c',b',d',P,Q,hPQ,hfeet⟩

end Paper2.Surfaces.HegdeThomas
