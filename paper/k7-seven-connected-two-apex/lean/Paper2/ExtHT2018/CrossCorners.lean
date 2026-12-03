module

public import Paper2.ExtHT2018.TwinEscape

/-! Marked corners in a circuit after contracting vertex trees. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U} [Finite U]

/-- On a circuit with four or more marked vertices, two adjacent marked
vertices have another marked neighbour when at most one rim vertex is
unmarked, or when the pair lies in a connected marked part of order at
least three. -/
theorem IsCircuit.adjacent_pair_has_marked_neighbour {C : F.Subgraph} (hC : IsCircuit C)
    {K : Set U} (hKC : K ⊆ C.verts) (hK : 4 ≤ K.ncard)
    {x y : U} (hx : x ∈ K) (_hy : y ∈ K) (hxy : C.Adj x y)
    (hsmall : (C.verts \ K).ncard ≤ 1 ∨
      ∃ L : Set U, L ⊆ K ∧ x ∈ L ∧ y ∈ L ∧ 2 < L.ncard ∧
        (C.coe.induce {z | z.val ∈ L}).Connected) :
    ∃ z ∈ K \ {x,y}, C.Adj x z ∨ C.Adj y z := by
  classical
  by_contra hn
  have other {a b : U} (h : C.Adj a b) : ∃ c, c ≠ b ∧ C.Adj a c := by
    obtain ⟨s,t,hst,he⟩ := exists_two_disk_neighbours hC a h.fst_mem
    rcases (he b).mp h with rfl | rfl
    · exact ⟨t,hst.symm,(he t).mpr (Or.inr rfl)⟩
    · exact ⟨s,hst,(he s).mpr (Or.inl rfl)⟩
  rcases hsmall with hsmall | ⟨L,hLK,hxL,hyL,hL,hconn⟩
  · obtain ⟨p,hpy,hxp⟩ := other hxy
    obtain ⟨q,hqx,hyq⟩ := other hxy.symm
    have hp : p ∈ C.verts \ K := ⟨hxp.snd_mem,fun h => hn
      ⟨p,⟨h,fun he => he.elim (C.adj_sub hxp).ne.symm hpy⟩,Or.inl hxp⟩⟩
    have hq : q ∈ C.verts \ K := ⟨hyq.snd_mem,fun h => hn
      ⟨q,⟨h,fun he => he.elim hqx (C.adj_sub hyq).ne.symm⟩,Or.inr hyq⟩⟩
    have hpq := (Set.ncard_le_one_iff_subsingleton.mp hsmall) hp hq
    have hsub : K ⊆ ({x,y,p} : Set U) :=
      fun z hz => mem_of_circuit_triangle hC hxy hxp (hpq.symm ▸ hyq) (hKC hz)
    have hcard := Set.ncard_le_ncard hsub
    have hn' : x ∉ ({y,p} : Set U) :=
      fun h => h.elim (C.adj_sub hxy).ne (C.adj_sub hxp).ne
    rw [Set.ncard_insert_of_notMem hn',Set.ncard_pair hpy.symm] at hcard
    omega
  · have hn' : ¬ L ⊆ ({x,y} : Set U) := by
      intro h
      have hh := ncard_le_ncard h
      rw [ncard_pair (C.adj_sub hxy).ne] at hh
      omega
    obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp hn'
    let X := {t : C.verts | t.val ∈ L}
    let J := C.coe.induce X
    have preserves {a b : X} (ha : a.val.val ∈ ({x,y} : Set U)) (hab : J.Adj a b) :
        b.val.val ∈ ({x,y} : Set U) := by
      change C.Adj a.val.val b.val.val at hab
      by_contra h
      have hb := hLK b.property
      exact hn ⟨b.val.val,⟨hb,h⟩,ha.elim (fun he => Or.inl (he ▸ hab))
        (fun he => Or.inr (he ▸ hab))⟩
    have walk {a b : X} (p : J.Walk a b) (ha : a.val.val ∈ ({x,y} : Set U)) :
        b.val.val ∈ ({x,y} : Set U) := by
      induction p with
      | nil => exact ha
      | cons h _ ih => exact ih (preserves ha h)
    obtain ⟨p⟩ := hconn.preconnected ⟨⟨x,hKC hx⟩,hxL⟩ ⟨⟨z,hKC (hLK hz)⟩,hz⟩
    exact hz' (walk p (Or.inl rfl))

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U} {C : F.Subgraph} {a b c d : U}

/-- Change the start of the circuit to the next marked corner. -/
theorem CyclicFour.rotate_one (h : CyclicFour C a b c d) : CyclicFour C b c d a := by
  classical
  obtain ⟨p,hp,rfl,i,j,k,hi,hij,hjk,hb,hc,hd⟩ := h
  have hbmem : b ∈ p.support := hb ▸ p.getVert_mem_support i.val
  let P := p.takeUntil b hbmem
  let Q := p.dropUntil b hbmem
  let R := p.rotate b hbmem
  have hlt : i.val < p.length := i.isLt
  have hsum : P.length + Q.length = p.length := by
    rw [← Walk.length_append, p.take_spec]
  have hba : b ≠ a := fun h => by
    have hh := hp.getVert_injOn' (show i.val ≤ p.length - 1 by omega)
      (show 0 ≤ p.length - 1 by omega) (hb.trans (h.trans p.getVert_zero.symm))
    omega
  have hplen : P.length = i.val :=
    hp.getVert_injOn' (show P.length ≤ p.length - 1 from
      Nat.le_pred_of_lt (Walk.length_takeUntil_lt_length hbmem hba))
      (show i.val ≤ p.length - 1 by omega) ((p.getVert_length_takeUntil hbmem).trans hb.symm)
  have hqlen : Q.length = p.length - i.val := by omega
  have hrlen : R.length = p.length := p.length_rotate b hbmem
  have hQ (n : ℕ) (hn : i.val ≤ n) : Q.getVert (n - i.val) = p.getVert n := by
    change (p.dropUntil b hbmem).getVert (n - i.val) = _
    conv_rhs =>
      rw [← p.take_spec hbmem,Walk.getVert_append,
        show (p.takeUntil b hbmem).length = i.val from hplen]
      simp only [not_lt_of_ge hn,ite_false]
  have first (n : ℕ) (hn : n < Q.length) : R.getVert n = Q.getVert n := by
    change (Q.append P).getVert n = _
    simp only [Walk.getVert_append,hn,ite_true]
  have endAt : R.getVert (p.length - i.val) = a := by
    change (Q.append P).getVert (p.length - i.val) = a
    rw [← hqlen,Walk.getVert_append]
    simp only [lt_irrefl,ite_false,Nat.sub_self,Walk.getVert_zero]
  have hc' : R.getVert (j.val - i.val) = c :=
    (first _ (by omega)).trans ((hQ j.val (le_of_lt hij)).trans hc)
  have hd' : R.getVert (k.val - i.val) = d := by
    have hl : i.val ≤ k.val := Nat.le_of_lt (lt_trans hij hjk)
    exact (first _ (by omega)).trans ((hQ k.val hl).trans hd)
  have hij' : i.val < j.val := hij
  have hjk' : j.val < k.val := hjk
  have hk : k.val < p.length := k.isLt
  refine ⟨R,hp.rotate hbmem,p.toSubgraph_rotate hbmem,⟨j.val-i.val,by omega⟩,
    ⟨k.val-i.val,by omega⟩,⟨p.length-i.val,by omega⟩,?_,?_,?_,hc',hd',endAt⟩
  · change 0 < j.val - i.val
    omega
  · change j.val - i.val < k.val - i.val
    omega
  · change k.val - i.val < p.length - i.val
    omega

/-- Traverse the circuit in the other direction from the same corner. -/
theorem CyclicFour.reverse (h : CyclicFour C a b c d) : CyclicFour C a d c b := by
  obtain ⟨p,hp,rfl,i,j,k,hi,hij,hjk,hb,hc,hd⟩ := h
  have hij' : i.val < j.val := hij
  have hjk' : j.val < k.val := hjk
  have hk : k.val < p.length := k.isLt
  have hlen := p.length_reverse
  have at_rev (l : ℕ) (hl : l ≤ p.length) :
      p.reverse.getVert (p.length - l) = p.getVert l := by
    rw [Walk.getVert_reverse,show p.length - (p.length - l) = l by omega]
  refine ⟨p.reverse,hp.reverse,p.toSubgraph_reverse,⟨p.length-k.val,by omega⟩,
    ⟨p.length-j.val,by omega⟩,⟨p.length-i.val,by omega⟩,?_,?_,?_,
    (at_rev _ k.isLt.le).trans hd,(at_rev _ j.isLt.le).trans hc,(at_rev _ i.isLt.le).trans hb⟩
  · change 0 < p.length - k.val
    omega
  · change p.length - k.val < p.length - j.val
    omega
  · change p.length - j.val < p.length - i.val
    omega

/-- A diagonal of four cyclically ordered corners is not an edge
of the circuit. -/
theorem CyclicFour.diagonal_not_adj (h : CyclicFour C a b c d) : ¬ C.Adj a c := by
  obtain ⟨p,hp,rfl,i,j,k,hi,hij,hjk,_,hc,_⟩ := h
  intro hac
  have hmem : c ∈ p.toSubgraph.neighborSet a := hac
  rw [hp.neighborSet_toSubgraph_endpoint] at hmem
  have hij' : i.val < j.val := hij
  have hjk' : j.val < k.val := hjk
  have hk : k.val < p.length := k.isLt
  rcases hmem with (h : c = p.snd) | (h : c = p.penultimate)
  · have hh := hp.getVert_injOn' (show j.val ≤ p.length - 1 by omega)
      (show 1 ≤ p.length - 1 by omega) (hc.trans h)
    omega
  · have hh := hp.getVert_injOn' (show j.val ≤ p.length - 1 by omega)
      (show p.length - 1 ≤ p.length - 1 from le_rfl) (hc.trans h)
    omega

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U} {C : F.Subgraph} {a b c d : U}

private theorem diagonals_rotate (a b c d : U) :
    addEdge (addEdge F a c) b d = addEdge (addEdge F b d) c a := by
  ext x y
  simp only [addEdge,sup_adj,fromRel_adj]
  tauto

private theorem diagonals_reverse (a b c d : U) :
    addEdge (addEdge F a c) b d = addEdge (addEdge F a c) d b :=
  addEdge_comm _ _ _

/-- Start a four-corner circuit at the first of three consecutive
marked vertices and orient it through the other two. The added
diagonals survive unchanged. -/
theorem CyclicFour.orient_adjacent_triple (h : CyclicFour C a b c d)
    {x y z : U} (hx : x ∈ ({a,b,c,d} : Set U)) (hy : y ∈ ({a,b,c,d} : Set U))
    (hz : z ∈ ({a,b,c,d} : Set U)) (hxy : C.Adj x y) (hyz : C.Adj y z) (hxz : x ≠ z) :
    ∃ w, CyclicFour C x y z w ∧ addEdge (addEdge F a c) b d = addEdge (addEdge F x z) y w := by
  suffices finish : ∀ {p q r}, CyclicFour C x p q r → y ∈ ({x,p,q,r} : Set U) →
      z ∈ ({x,p,q,r} : Set U) →
      addEdge (addEdge F a c) b d = addEdge (addEdge F x q) p r →
      ∃ w, CyclicFour C x y z w ∧ addEdge (addEdge F a c) b d = addEdge (addEdge F x z) y w by
    rcases hx with (hx : x = a) | (hx : x = b) | (hx : x = c) | (hx : x = d)
    · subst x
      exact finish h hy hz rfl
    · subst x
      have hY : y ∈ ({b,c,d,a} : Set U) := by simpa [or_comm,or_assoc,or_left_comm] using hy
      have hZ : z ∈ ({b,c,d,a} : Set U) := by simpa [or_comm,or_assoc,or_left_comm] using hz
      exact finish h.rotate_one hY hZ (diagonals_rotate _ _ _ _)
    · subst x
      have hY : y ∈ ({c,d,a,b} : Set U) := by simpa [or_comm,or_assoc,or_left_comm] using hy
      have hZ : z ∈ ({c,d,a,b} : Set U) := by simpa [or_comm,or_assoc,or_left_comm] using hz
      exact finish h.rotate_one.rotate_one hY hZ
        ((diagonals_rotate _ _ _ _).trans (diagonals_rotate _ _ _ _))
    · subst x
      have hY : y ∈ ({d,a,b,c} : Set U) := by simpa [or_comm,or_assoc,or_left_comm] using hy
      have hZ : z ∈ ({d,a,b,c} : Set U) := by simpa [or_comm,or_assoc,or_left_comm] using hz
      exact finish h.rotate_one.rotate_one.rotate_one hY hZ
        ((diagonals_rotate _ _ _ _).trans ((diagonals_rotate _ _ _ _).trans (diagonals_rotate _ _ _ _)))
  intro p q r h' hy' hz' he
  rcases hy' with (hy' : y = x) | (hy' : y = p) | (hy' : y = q) | (hy' : y = r)
  · exact ((C.adj_sub hxy).ne hy'.symm).elim
  · subst y
    rcases hz' with (hz' : z = x) | (hz' : z = p) | (hz' : z = q) | (hz' : z = r)
    · exact (hxz hz'.symm).elim
    · exact ((C.adj_sub hyz).ne hz'.symm).elim
    · subst z
      exact ⟨r,h',he⟩
    · exact (h'.rotate_one.diagonal_not_adj (hz' ▸ hyz)).elim
  · exact (h'.diagonal_not_adj (hy' ▸ hxy)).elim
  · subst y
    rcases hz' with (hz' : z = x) | (hz' : z = p) | (hz' : z = q) | (hz' : z = r)
    · exact (hxz hz'.symm).elim
    · exact (h'.rotate_one.diagonal_not_adj (hz' ▸ hyz).symm).elim
    · subst z
      exact ⟨p,h'.reverse,he.trans (diagonals_reverse _ _ _ _)⟩
    · exact ((C.adj_sub hyz).ne hz'.symm).elim

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.HegdeThomas.ExpansionProjection

open SimpleGraph Set

variable {U V : Type} [Finite U] [Finite V] {F : SimpleGraph U} {H : SimpleGraph V}

/-- When each unmarked vertex of a lifted triangle is alone in its
fibre, an edge between two marked vertices in one fibre has a third
marked vertex adjacent to one end on the lifted circuit. -/
theorem Tracks.adjacent_mates_have_marked_neighbour
    {P : ExpansionProjection F H} {C : F.Subgraph} {E : H.Subgraph}
    (hTrack : P.Tracks C E) (hE : IsCircuit E) (hC : C.verts.ncard ≤ 3)
    {K : Set V} (hK : 4 ≤ K.ncard) (hKE : K ⊆ E.verts)
    (hsingleton : ∀ z ∈ E.verts \ K, ∀ w, P.project w = P.project z → w = z)
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) (hxy : E.Adj x y) (he : P.project x = P.project y) :
    ∃ z ∈ K \ {x,y}, E.Adj x z ∨ E.Adj y z := by
  classical
  refine hE.adjacent_pair_has_marked_neighbour hKE hK hx hy hxy ?_
  by_cases hsmall : (E.verts \ K).ncard ≤ 1
  · exact Or.inl hsmall
  apply Or.inr
  obtain ⟨r,hr,s,hs,hrs⟩ := (Set.one_lt_ncard (s := E.verts \ K)).mp (by omega)
  have hrps : P.project r ≠ P.project s := fun h => hrs (hsingleton s hs r h)
  have ne_proj {w : V} (hw : w ∈ K) {a : V} (ha : a ∈ E.verts \ K) :
      P.project w ≠ P.project a := fun eq => ha.2 (hsingleton a ha w eq ▸ hw)
  have h₃ : ({P.project r,P.project s,P.project x} : Set U).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hrps,(ne_proj hx hr).symm]),
      Set.ncard_pair (ne_proj hx hs).symm]
  have hall : ({P.project r,P.project s,P.project x} : Set U) = C.verts := by
    refine Set.eq_of_subset_of_ncard_le ?_ (by rw [h₃]; exact hC)
    rintro _ (rfl | rfl | rfl)
    · exact hTrack.mem_project hr.1
    · exact hTrack.mem_project hs.1
    · exact hTrack.mem_project (hKE hx)
  have hmark {w : V} (hw : w ∈ K) : P.project w = P.project x := by
    have hw' := hTrack.mem_project (hKE hw)
    rw [← hall] at hw'
    exact (hw'.resolve_left (ne_proj hw hr)).resolve_left (ne_proj hw hs)
  have hmiss {w : V} (hw : w ∈ E.verts) (hw' : P.project w = P.project x) : w ∈ K := by
    by_contra hn
    have hxw := hsingleton w ⟨hw,hn⟩ x hw'.symm
    have hyw := hsingleton w ⟨hw,hn⟩ y (he.symm.trans hw'.symm)
    exact (E.adj_sub hxy).ne (hxw.trans hyw.symm)
  obtain ⟨Q,hQ⟩ := hTrack
  let p := Q.project ⟨x,hKE hx⟩
  have ht : {z : E.verts | z.val ∈ K} = {z : E.verts | Q.project z = p} := by
    ext z
    change z.val ∈ K ↔ Q.project z = p
    refine ⟨fun h => Subtype.ext ((hQ z).trans ((hmark h).trans (hQ ⟨x,hKE hx⟩).symm)),
      fun h => hmiss z.property ((hQ z).symm.trans ((congrArg Subtype.val h).trans (hQ ⟨x,hKE hx⟩)))⟩
  exact ⟨K,subset_rfl,hx,hy,by omega,ht.symm ▸ Q.connected p⟩

end Paper2.Surfaces.HegdeThomas.ExpansionProjection

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U : Type} {F : SimpleGraph U} {C : F.Subgraph} {a b c d : U}

/-- The four marked corners are distinct, with their underlying vertex
set supported on the circuit. -/
theorem CyclicFour.corner_facts (h : CyclicFour C a b c d) :
    ({a,b,c,d} : Set U) ⊆ C.verts ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨p,hp,rfl,i,j,k,hi,hij,hjk,hb,hc,hd⟩ := h
  have ha : p.getVert 0 = a := p.getVert_zero
  have hij' : i.val < j.val := hij
  have hjk' : j.val < k.val := hjk
  have hk : k.val < p.length := k.isLt
  have mem {x : U} {n : ℕ} (hn : p.getVert n = x) : x ∈ p.toSubgraph.verts :=
    (Walk.mem_verts_toSubgraph p).mpr (hn ▸ p.getVert_mem_support n)
  have ne {x y : U} {n m : ℕ} (hnm : n < m) (hm : m < p.length)
      (hx : p.getVert n = x) (hy : p.getVert m = y) : x ≠ y := by
    intro h
    have he := hp.getVert_injOn' (show n ≤ p.length - 1 by omega)
      (show m ≤ p.length - 1 by omega) (hx.trans (h.trans hy.symm))
    omega
  exact ⟨by rintro _ (rfl | rfl | rfl | rfl); exacts [mem ha,mem hb,mem hc,mem hd],
    ne hi i.isLt ha hb,ne (by omega) j.isLt ha hc,ne (by omega) k.isLt ha hd,
    ne hij' j.isLt hb hc,ne (by omega) k.isLt hb hd,ne hjk' k.isLt hc hd⟩

end Paper2.Surfaces.HegdeThomas
