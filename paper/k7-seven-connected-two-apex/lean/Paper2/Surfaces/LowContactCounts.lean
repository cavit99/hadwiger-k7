module

public import Paper2.Surfaces.RootedPrefixes
import Paper2.Returns
import Paper2.SectionSeparator
import Paper2.Surfaces.MeshRouting
import Mathlib.Data.Fin.Tuple.Sort

/-! The marked-path argument for bounding the components omitted by
vortex surgery. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Set

variable {V : Type} [Finite V] {G : SimpleGraph V}

omit [Finite V] in
private theorem closed_path_of_two_arms {a b : V} (p q : G.Walk a b)
    (hp : p.IsPath) (hq : q.IsPath) (hpLong : 2 ≤ p.length) (hqLong : 2 ≤ q.length)
    (hMeet : ∀ x ∈ p.support, x ∈ q.support → x = a ∨ x = b) :
    ∃ (z : V) (w : G.Walk a z), G.Adj a z ∧ w.IsPath ∧
      4 ≤ ({x | x ∈ w.support} : Set V).ncard ∧
      {x | x ∈ w.support} = {x | x ∈ p.support} ∪ {x | x ∈ q.support} := by
  classical
  let c := p.append q.reverse
  have hc : c.IsCycle := by
    apply hp.isCycle_append hq.reverse ?_ (Or.inl (by omega))
    rw [List.disjoint_left]
    intro x hx hy
    have hx' := p.support.tail_subset hx
    have hy' := q.reverse.support.tail_subset hy
    rw [Walk.support_reverse,List.mem_reverse] at hy'
    rcases hMeet x hx' hy' with rfl | rfl
    · have hnodup := hp.support_nodup
      rw [← p.cons_tail_support,List.nodup_cons] at hnodup
      exact hnodup.1 hx
    · have hnodup := hq.reverse.support_nodup
      rw [← q.reverse.cons_tail_support,List.nodup_cons] at hnodup
      exact hnodup.1 hy
  let w := c.dropLast
  have hW := hc.isPath_dropLast
  have hNotNil : ¬ c.Nil := hc.not_nil
  refine ⟨c.penultimate,w,(c.adj_penultimate hNotNil).symm,hW,?_,?_⟩
  · have he : (↑w.support.toFinset : Set V) = {x | x ∈ w.support} := by ext; simp
    rw [← he, Set.ncard_coe_finset, List.toFinset_card_of_nodup hW.support_nodup, Walk.length_support]
    have hl := c.length_dropLast_add_one hNotNil
    change w.length + 1 = c.length at hl
    rw [hl]
    simp only [c, Walk.length_append, Walk.length_reverse]
    omega
  · ext x
    change x ∈ w.support ↔ x ∈ p.support ∨ x ∈ q.support
    have hEq : x ∈ c.support ↔ x ∈ w.support := by
      rw [← c.support_dropLast_concat hNotNil, List.mem_append, List.mem_singleton]
      exact ⟨fun h => h.elim id (fun h => h.symm ▸ w.start_mem_support),Or.inl⟩
    rw [← hEq]
    simp [c]

/-- Taking two of three internally disjoint routes between two marks
produces a cycle leaving six marks unused. The cycle has at least four
vertices when the marked endpoints are non-adjacent. -/
theorem marked_cycle_of_three_arms {a b : V} (P : Fin 3 → G.Walk a b)
    (hPath : ∀ i, (P i).IsPath) (hLong : ∀ i, 2 ≤ (P i).length)
    (hMeet : ∀ ⦃i j : Fin 3⦄, i ≠ j → ∀ x ∈ (P i).support, x ∈ (P j).support → x = a ∨ x = b)
    (X : Set V) (hX : 18 ≤ X.ncard) :
    ∃ (z : V) (w : G.Walk a z), G.Adj a z ∧ w.IsPath ∧
      4 ≤ ({x | x ∈ w.support} : Set V).ncard ∧ 6 ≤ (X \ {x | x ∈ w.support}).ncard := by
  let S (i : Fin 3) : Set V := {x | x ∈ (P i).support}
  let C : Fin 3 → Set V := ![S 1 ∪ S 2, S 0 ∪ S 2, S 0 ∪ S 1]
  have hSome : ∃ i, 6 ≤ (X \ C i).ncard := by
    by_contra! h
    let R := (X \ C 0) ∪ (X \ C 1) ∪ (X \ C 2)
    have hSub : X ⊆ ({a,b} : Set V) ∪ R := by
      intro x hx
      by_cases hAB : x ∈ ({a,b} : Set V)
      · exact Or.inl hAB
      have hAvoid {i j : Fin 3} (hij : i ≠ j) (hxi : x ∈ S i) : x ∉ S j :=
        fun hxj => hAB (hMeet hij x hxi hxj)
      right
      by_cases h0 : x ∈ S 0
      · exact Or.inl (Or.inl ⟨hx,fun h' => h'.elim
          (hAvoid (by decide : (0 : Fin 3) ≠ 1) h0)
          (hAvoid (by decide : (0 : Fin 3) ≠ 2) h0)⟩)
      by_cases h1 : x ∈ S 1
      · exact Or.inl (Or.inr ⟨hx,fun h' => h'.elim h0
          (hAvoid (by decide : (1 : Fin 3) ≠ 2) h1)⟩)
      exact Or.inr ⟨hx,fun h' => h'.elim h0 h1⟩
    have hCard := ncard_le_ncard hSub
    have hPair : ({a,b} : Set V).ncard ≤ 2 := (ncard_insert_le ..).trans_eq (by simp)
    have hUnion := ncard_union_le ({a,b} : Set V) R
    have hR := ncard_union_le ((X \ C 0) ∪ (X \ C 1)) (X \ C 2)
    change R.ncard ≤ _ at hR
    have hR' := ncard_union_le (X \ C 0) (X \ C 1)
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    omega
  obtain ⟨i,hi⟩ := hSome
  have go (j k : Fin 3) (hne : j ≠ k) (hC : C i = S j ∪ S k) :
      ∃ (z : V) (w : G.Walk a z), G.Adj a z ∧ w.IsPath ∧
        4 ≤ ({x | x ∈ w.support} : Set V).ncard ∧ 6 ≤ (X \ {x | x ∈ w.support}).ncard := by
    obtain ⟨z,w,hw,hwPath,hwSize,he⟩ := closed_path_of_two_arms (P j) (P k)
      (hPath j) (hPath k) (hLong j) (hLong k) (hMeet hne)
    refine ⟨z,w,hw,hwPath,hwSize,?_⟩
    rwa [he,← hC]
  fin_cases i
  · exact go 1 2 (by decide) rfl
  · exact go 0 2 (by decide) rfl
  · exact go 0 1 (by decide) rfl

/-- A set separating paths from marked sources to all of a cycle gives
shores of the same order with this cycle on the second closed shore. -/
theorem cycle_linkage_of_shore_bound {X C : Set V} (hOmitted : 3 ≤ (X \ C).ncard)
    (hBound : ∀ A B : Set V, Disjoint A B → (A ∩ X).Nonempty → C ⊆ B ∪ (A ∪ B)ᶜ →
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → 3 ≤ (A ∪ B)ᶜ.ncard) :
    HasDisjointPaths G (X \ C) C 3 := by
  classical
  apply Menger.exists_disjointPaths _ _ _ inferInstance
  intro Z hHit
  by_contra! hz
  let A : Set V := {v | ∃ hv : v ∉ Z, ∃ x ∈ X \ C, ∃ hx : x ∉ Z,
    (delete G Z).Reachable ⟨x,hx⟩ ⟨v,hv⟩}
  let B := Zᶜ \ A
  have hAs : A ⊆ Zᶜ := fun _ h => h.choose
  have hAB : A ∪ B = Zᶜ := Set.union_sdiff_cancel hAs
  obtain ⟨x,hx,hxZ⟩ := exists_mem_notMem_of_ncard_lt_ncard (hz.trans_le hOmitted)
  have hA : (A ∩ X).Nonempty := ⟨x,⟨hxZ,x,hx,hxZ,Reachable.rfl⟩,hx.1⟩
  have hCb : C ⊆ B ∪ (A ∪ B)ᶜ := by
    intro y hy
    by_cases hyZ : y ∈ Z
    · exact Or.inr (by rwa [hAB,compl_compl])
    · left
      refine ⟨hyZ,?_⟩
      rintro ⟨hyZ',u,hu,huZ,⟨p⟩⟩
      let f : delete G Z →g G := (Embedding.induce Zᶜ).toHom
      obtain ⟨v,hv,hvZ⟩ := hHit ⟨u,y,p.toPath.val.map f,
        p.toPath.property.map Subtype.val_injective,hu,hy⟩
      change v ∈ (p.toPath.val.map f).support at hv
      rw [Walk.support_map] at hv
      obtain ⟨w,_,hEq⟩ := List.mem_map.mp hv
      change w.val = v at hEq
      exact w.property (hEq.symm ▸ hvZ)
  have hSep (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ B) : ¬ G.Adj a b := by
    intro he
    obtain ⟨haZ,u,hu,huZ,hP⟩ := ha
    exact hb.2 ⟨hb.1,u,hu,huZ,hP.trans
      (show (delete G Z).Adj ⟨a,haZ⟩ ⟨b,hb.1⟩ from he).reachable⟩
  exact hz.not_ge (by simpa only [hAB,compl_compl] using hBound A B disjoint_sdiff_right hA hCb hSep)

omit [Finite V] in
/-- Cut connectivity between prescribed marks gives paths between them
while avoiding any two other labels. -/
theorem reachable_between_marks_of_shore_bound {X : Set V}
    (hBound : ∀ A B : Set V, Disjoint A B → (A ∩ X).Nonempty → (B ∩ X).Nonempty →
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → 3 ≤ (A ∪ B)ᶜ.ncard)
    {Z : Set V} (hZ : Z.ncard < 3)
    (a b : ↥Zᶜ) (ha : a.val ∈ X) (hb : b.val ∈ X) :
    (delete G Z).Reachable a b := by
  classical
  by_contra hn
  let A : Set V := {v | ∃ hv : v ∉ Z, (delete G Z).Reachable a ⟨v,hv⟩}
  let B := Zᶜ \ A
  have hAs : A ⊆ Zᶜ := fun _ h => h.choose
  have hAB : A ∪ B = Zᶜ := Set.union_sdiff_cancel hAs
  have hA : (A ∩ X).Nonempty := ⟨a.val,⟨a.property,Reachable.rfl⟩,ha⟩
  have hB : (B ∩ X).Nonempty := ⟨b.val,⟨b.property,fun ⟨_,h⟩ => hn h⟩,hb⟩
  have hSep (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ B) : ¬ G.Adj u v := by
    intro he
    obtain ⟨huZ,hP⟩ := hu
    exact hv.2 ⟨hv.1,hP.trans
      (show (delete G Z).Adj ⟨u,huZ⟩ ⟨v,hv.1⟩ from he).reachable⟩
  exact hZ.not_ge (by simpa only [hAB,compl_compl] using hBound A B disjoint_sdiff_right hA hB hSep)

/-- The two marked ends of a theta can be chosen from any pair of
nonadjacent marks, because a smaller path cut would separate those marks. -/
theorem three_arms_between_marks {X : Set V}
    (hBound : ∀ A B : Set V, Disjoint A B → (A ∩ X).Nonempty → (B ∩ X).Nonempty →
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → 3 ≤ (A ∪ B)ᶜ.ncard)
    {a b : V} (hab : a ≠ b) (ha : a ∈ X) (hb : b ∈ X) (hNoAdj : ¬ G.Adj a b) :
    ∃ P : Fin 3 → G.Walk a b,
      (∀ i, (P i).IsPath) ∧ (∀ i, 2 ≤ (P i).length) ∧
      ∀ ⦃i j : Fin 3⦄, i ≠ j → ∀ x ∈ (P i).support, x ∈ (P j).support → x = a ∨ x = b := by
  classical
  let B : Set V := {a,b}
  have hLinkage : HasDisjointPaths (delete G B) {v | G.Adj a v.val} {v | G.Adj b v.val} 3 := by
    apply Menger.exists_disjointPaths _ _ _ inferInstance
    intro T hHit
    by_contra! hSmall
    let Z : Set V := Subtype.val '' T
    have hZ : Z.ncard < 3 := by
      rw [show Z = Subtype.val '' T by rfl, ncard_image_of_injective _ Subtype.val_injective]
      exact hSmall
    have haZ : a ∉ Z := by
      rintro ⟨x,_,he⟩
      exact x.property (Or.inl he)
    have hbZ : b ∉ Z := by
      rintro ⟨x,_,he⟩
      exact x.property (Or.inr he)
    obtain ⟨q⟩ := reachable_between_marks_of_shore_bound hBound hZ ⟨a,haZ⟩ ⟨b,hbZ⟩ ha hb
    let f : delete G Z →g G := (Embedding.induce Zᶜ).toHom
    let p : G.Walk a b := q.toPath.val.map f
    have hp : p.IsPath := q.toPath.property.map Subtype.val_injective
    have pAvoid (x : V) (hx : x ∈ p.support) : x ∉ Z := by
      change x ∈ (q.toPath.val.map f).support at hx
      rw [Walk.support_map] at hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact y.property
    have pNonempty : ¬ p.Nil := Walk.not_nil_of_ne hab
    have pNotEdge : p.length ≠ 1 := fun h => hNoAdj (Walk.exists_length_eq_one_iff.mp ⟨p,h⟩)
    have pTailNonempty : ¬ p.tail.Nil := by
      rw [← Walk.length_eq_zero_iff,Walk.length_tail]
      have h := (Walk.not_nil_iff_lt_length.mp pNonempty)
      omega
    let r := p.tail.dropLast
    have hSupport : a :: (r.support ++ [b]) = p.support := by
      rw [show r.support ++ [b] = p.tail.support from p.tail.support_dropLast_concat pTailNonempty]
      exact p.cons_support_tail pNonempty
    have hNodup := hp.support_nodup
    rw [← hSupport,List.nodup_cons,List.nodup_append'] at hNodup
    have hIn (x : V) (hx : x ∈ r.support) : x ∈ p.support := by
      rw [← hSupport]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    have hOutside (x : V) (hx : x ∈ r.support) : x ∈ Bᶜ := by
      rintro (rfl | rfl)
      · exact hNodup.1 (List.mem_append_left _ hx)
      · exact List.disjoint_left.mp hNodup.2.2.2 hx (by simp)
    let s := r.induce Bᶜ hOutside
    let g : G.induce Bᶜ →g G := (Embedding.induce Bᶜ).toHom
    have hMap : s.map g = r := r.map_induce hOutside
    have hs : s.IsPath := by
      apply (Walk.isPath_map_iff_of_injective (f := g) Subtype.val_injective).mp
      rw [hMap]
      exact hp.tail.dropLast
    obtain ⟨x,hx,hxT⟩ := hHit ⟨_,_,s,hs,p.adj_snd pNonempty,p.tail.adj_penultimate pTailNonempty |>.symm⟩
    have hxR : x.val ∈ r.support := by
      change x ∈ (r.induce Bᶜ hOutside).support at hx
      rw [Walk.support_induce,List.mem_attachWith] at hx
      exact hx
    exact pAvoid x.val (hIn _ hxR) ⟨x,hxT,rfl⟩
  obtain ⟨A,hA⟩ := hLinkage
  let f : delete G B →g G := (Embedding.induce Bᶜ).toHom
  let mid (i : Fin 3) : G.Walk (A i).first.val (A i).last.val := (A i).walk.map f
  have hOutside (i : Fin 3) {x : V} (hx : x ∈ (mid i).support) : x ∉ B := by
    change x ∈ ((A i).walk.map f).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact y.property
  have hHead (i : Fin 3) : G.Adj a (A i).first.val := (A i).first_mem
  have hTail (i : Fin 3) : G.Adj (A i).last.val b := (show G.Adj b (A i).last.val from (A i).last_mem).symm
  let P (i : Fin 3) : G.Walk a b := ((mid i).cons (hHead i)).concat (hTail i)
  refine ⟨P,?_,?_,?_⟩
  · intro i
    have hPath : (mid i).IsPath := (A i).isPath.map Subtype.val_injective
    refine (hPath.cons (fun h => hOutside i h (Or.inl rfl))).concat ?_ _
    intro h
    change b ∈ a :: (mid i).support at h
    rw [List.mem_cons] at h
    exact h.elim hab.symm (fun h' => hOutside i h' (Or.inr rfl))
  · intro i
    change 2 ≤ (((mid i).cons (hHead i)).concat (hTail i)).length
    rw [Walk.length_concat,Walk.length_cons]
    omega
  · intro i j hij x hx hy
    by_contra hn
    have hReduce (k : Fin 3) (h : x ∈ (P k).support) : x ∈ (mid k).support := by
      change x ∈ (((mid k).cons (hHead k)).concat (hTail k)).support at h
      rw [Walk.support_concat] at h
      change x ∈ (a :: (mid k).support) ++ [b] at h
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
      exact ((h.resolve_right (fun h => hn (Or.inr h))).resolve_left (fun h => hn (Or.inl h)))
    have h0 := hReduce i hx
    have h1 := hReduce j hy
    change x ∈ ((A i).walk.map f).support at h0
    change x ∈ ((A j).walk.map f).support at h1
    rw [Walk.support_map] at h0 h1
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h0
    obtain ⟨v,hv,he⟩ := List.mem_map.mp h1
    exact Set.disjoint_left.mp (hA hij) hu (Subtype.val_injective he ▸ hv)

private def pathInterval {L : List V} (a b : ℕ) : Set V :=
  {x | ∃ n : Fin L.length, a ≤ n.val ∧ n.val < b ∧ L.get n = x}

omit [Finite V] in
private theorem pathInterval_connected {L : List V} (hChain : L.IsChain G.Adj)
    {a b : ℕ} (hab : a < b) (hb : b ≤ L.length) :
    (G.induce (pathInterval (L := L) a b)).Connected := by
  let F := (L.drop a).take (b-a)
  have hLen : F.length = b-a := by
    simp [F, List.length_take, List.length_drop, Nat.min_eq_left (by omega : b-a ≤ L.length-a)]
  have hNonempty : F ≠ [] := by
    intro he
    rw [he,List.length_nil] at hLen
    omega
  have hSet : pathInterval (L := L) a b = {x | x ∈ F} := by
    ext x
    change (∃ n : Fin L.length, a ≤ n.val ∧ n.val < b ∧ L.get n = x) ↔ x ∈ F
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨n,hnA,hnB,rfl⟩
      have hn : n.val-a < F.length := by omega
      refine ⟨n.val-a,hn,?_⟩
      simp [F,Nat.add_sub_of_le hnA]
    · rintro ⟨n,hn,rfl⟩
      have hn' : a+n < L.length := by omega
      exact ⟨⟨a+n,hn'⟩,by change a ≤ a+n; omega,by change a+n < b; omega,by simp [F]⟩
  let p := Walk.ofSupport F hNonempty ((hChain.drop a).take (b-a))
  rw [hSet, ← Walk.support_ofSupport hNonempty ((hChain.drop a).take (b-a))]
  exact p.connected_induce_support

omit [Finite V] in
/-- Three distinct contacts on a path with an edge between its endpoints
root a triangle minor on that path. -/
theorem rooted_triangle_on_path {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (hab : G.Adj a b) (root : Fin 3 ↪ V) (hRoot : ∀ i, root i ∈ p.support) :
    ∃ M : MinorModel (clique 3) G, ∀ i, root i ∈ M.bag i ∧ M.bag i ⊆ {x | x ∈ p.support} := by
  classical
  let L := p.support
  let k (i : Fin 3) := L.idxOf (root i)
  have hk i : k i < L.length := List.idxOf_lt_length_iff.mpr (hRoot i)
  have hVal (i : Fin 3) : L[k i]'(hk i) = root i := List.getElem_idxOf (hk i)
  have hKinj : Function.Injective k := by
    intro i j h
    apply root.injective
    rw [← hVal i, ← hVal j]
    simp only [h]
  let σ := Tuple.sort k
  let t i := k (σ i)
  have hOrder : StrictMono t := (Tuple.monotone_sort k).strictMono_of_injective (hKinj.comp σ.injective)
  have h01 : t 0 < t 1 := hOrder (by decide : (0 : Fin 3) < 1)
  have h12 : t 1 < t 2 := hOrder (by decide : (1 : Fin 3) < 2)
  have hLast : t 2 < L.length := hk (σ 2)
  let lo : Fin 3 → ℕ := ![0,t 1,t 2]
  let hi : Fin 3 → ℕ := ![t 1,t 2,L.length]
  let B (i : Fin 3) := pathInterval (L := L) (lo i) (hi i)
  have hConn (i : Fin 3) : (G.induce (B i)).Connected := by
    have hLen : L.length = p.length + 1 := p.length_support
    apply pathInterval_connected (L := L) p.isChain_adj_support
    · fin_cases i <;> simp [lo,hi] <;> omega
    · fin_cases i <;> simp [hi] <;> omega
  have hDisjoint : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j hne
    apply Set.disjoint_left.mpr
    rintro x ⟨v,hv,hv',rfl⟩ ⟨w,hw,hw',he⟩
    have hEq : w = v := (List.nodup_iff_injective_get.mp hp.support_nodup) he
    subst w
    fin_cases i <;> fin_cases j <;> simp [lo,hi] at * <;> omega
  have hEdge (i : ℕ) (h : i + 1 < L.length) :
      G.Adj (L[i]'(by omega)) (L[i+1]'h) := by
    have hLen : L.length = p.length + 1 := p.length_support
    rw [p.support_getElem_eq_getVert,p.support_getElem_eq_getVert]
    exact p.adj_getVert_succ (by omega)
  have hForward (i j : Fin 3) (hij : i < j) :
      ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y := by
    fin_cases i <;> fin_cases j <;> simp at hij
    · have h1 : t 1 < L.length := by omega
      have h0 : 0 < t 1 := by omega
      refine ⟨L[t 1-1]'(by omega),⟨⟨t 1-1,by omega⟩,Nat.zero_le _,by change t 1-1 < t 1; omega,rfl⟩,
        L[t 1]'h1,⟨⟨t 1,h1⟩,le_rfl,h12,rfl⟩,?_⟩
      have heq : t 1-1+1 = t 1 := by omega
      simpa only [heq] using hEdge (t 1-1) (by omega)
    · have heA : L[0]'(by omega) = a := by
        rw [p.support_getElem_eq_getVert,p.getVert_zero]
      have hLen : L.length = p.length + 1 := p.length_support
      have heB : L[L.length-1]'(by omega) = b := by
        rw [p.support_getElem_eq_getVert,show L.length-1 = p.length by omega,p.getVert_length]
      refine ⟨a,⟨⟨0,by omega⟩,le_rfl,by change 0 < t 1; omega,heA⟩,
        b,⟨⟨L.length-1,by omega⟩,by change t 2 ≤ L.length-1; omega,
          by change L.length-1 < L.length; omega,heB⟩,hab⟩
    · have h0 : 0 < t 2 := by omega
      refine ⟨L[t 2-1]'(by omega),⟨⟨t 2-1,by omega⟩,by change t 1 ≤ t 2-1; omega,
        by change t 2-1 < t 2; omega,rfl⟩,
        L[t 2]'hLast,⟨⟨t 2,hLast⟩,le_rfl,hLast,rfl⟩,?_⟩
      have heq : t 2-1+1 = t 2 := by omega
      simpa only [heq] using hEdge (t 2-1) (by omega)
  have hContact (i j : Fin 3) (hij : i ≠ j) :
      ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hForward i j h
    · obtain ⟨y,hy,x,hx,he⟩ := hForward j i h
      exact ⟨x,hx,y,hy,he.symm⟩
  have hRootB (i : Fin 3) : root (σ i) ∈ B i := by
    refine ⟨⟨t i,hk (σ i)⟩,?_,?_,hVal (σ i)⟩ <;>
      fin_cases i <;> simp [lo,hi] <;> omega
  refine ⟨{
    bag := fun i => B (σ.symm i)
    connected := fun i => hConn (σ.symm i)
    disjoint := fun _ _ h => hDisjoint (σ.symm.injective.ne h)
    contact := fun {i j} h => hContact _ _ (σ.symm.injective.ne h.ne) }, ?_⟩
  intro i
  refine ⟨by simpa using hRootB (σ.symm i), fun x hx => ?_⟩
  change x ∈ B (σ.symm i) at hx
  obtain ⟨n,_,_,he⟩ := hx
  exact he ▸ List.get_mem _ _

/-- Three marks root a triangle model, with three further marks disjoint
from every bag.  The three leads come from marks outside the path. -/
theorem marked_triangle_of_cycle_linkage {a b : V} (p : G.Walk a b) (hab : G.Adj a b)
    (hPath : p.IsPath) (X : Set V) (hOmitted : 6 ≤ (X \ {x | x ∈ p.support}).ncard)
    (hLinkage : HasDisjointPaths G (X \ {x | x ∈ p.support}) {x | x ∈ p.support} 3) :
    ∃ (M : MinorModel (clique 3) G) (r : Fin 3 → V),
      (∀ i, r i ∈ X ∩ M.bag i) ∧ 3 ≤ (X \ ⋃ i, M.bag i).ncard := by
  let C : Set V := {x | x ∈ p.support}
  let O := X \ C
  have hOmitted' : 6 ≤ O.ncard := hOmitted
  obtain ⟨P,hP⟩ := hLinkage
  let A (i : Fin 3) : ConnectingPath G O C :=
    ⟨(P i).first,(P i).last,(P i).first_mem,(P i).last_mem,(P i).walk,(P i).isPath⟩
  choose Q hQ hQO hQC using fun i => ConnectingPath.trim_to_contacts (A i)
  have hDisj : Pairwise (fun i j =>
      Disjoint {x | x ∈ (Q i).walk.support} {x | x ∈ (Q j).walk.support}) :=
    fun i j h => (hP h).mono (fun x hx => hQ i x hx) (fun x hx => hQ j x hx)
  let r : Fin 3 ↪ V := ⟨fun i => (Q i).finish, by
    intro i j h
    change (Q i).finish = (Q j).finish at h
    by_contra hne
    exact Set.disjoint_left.mp (hDisj hne) (Q i).walk.end_mem_support
      (h.symm ▸ (Q j).walk.end_mem_support)⟩
  obtain ⟨M,hM⟩ := rooted_triangle_on_path p hPath hab r (fun i => (Q i).finish_mem)
  have hClean ⦃i j : Fin 3⦄ (hne : i ≠ j) :
      Disjoint {x | x ∈ (Q i).walk.support} (M.bag j) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hBag
    have hIn := (hM j).2 hBag
    have hnStart : x ≠ (Q i).start := fun h => (Q i).start_mem.2 (h ▸ hIn)
    by_cases hnEnd : x = (Q i).finish
    · exact Set.disjoint_left.mp (M.disjoint hne) (hnEnd.symm ▸ (hM i).1) hBag
    · exact Set.disjoint_left.mp (hQC i) ⟨hx,hnStart,hnEnd⟩ hIn
  let N := attachPrefixes M (fun i => (Q i).walk) (fun i => (hM i).1) hDisj hClean
  refine ⟨N,fun i => (Q i).start,fun i =>
    ⟨(Q i).start_mem.1,Or.inr (Q i).walk.start_mem_support⟩,?_⟩
  let Z := O \ range fun i => (Q i).start
  have hCover : O ⊆ Z ∪ range (fun i => (Q i).start) := by
    intro x hx
    by_cases h : x ∈ range (fun i => (Q i).start)
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩
  have hRange : (range (fun i => (Q i).start)).ncard ≤ 3 := by
    rw [← image_univ]
    exact (ncard_image_le (s := (univ : Set (Fin 3)))).trans_eq (by simp)
  have hZ : 3 ≤ Z.ncard := by
    have hMono := ncard_le_ncard hCover
    have hSum := ncard_union_le Z (range (fun i => (Q i).start))
    omega
  apply hZ.trans (ncard_le_ncard ?_)
  rintro x ⟨hx,hxStart⟩
  refine ⟨hx.1,fun he => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp he
  rcases hi with hM' | hQ'
  · exact hx.2 ((hM i).2 hM')
  · have hnFin : x ≠ (Q i).finish := fun h => hx.2 (h.symm ▸ (Q i).finish_mem)
    exact Set.disjoint_left.mp (hQO i) ⟨hQ',fun h => hxStart ⟨i,h.symm⟩,hnFin⟩ hx

omit [Finite V] in
/-- Every vertex on a closed path has two distinct neighbours on it. -/
theorem closed_path_has_two_neighbours {a b : V} (p : G.Walk a b)
    (hP : p.IsPath) (hab : G.Adj a b) (hSize : 4 ≤ ({v | v ∈ p.support} : Set V).ncard)
    {x : V} (hx : x ∈ p.support) :
    ∃ u v, u ∈ p.support ∧ v ∈ p.support ∧ u ≠ v ∧ G.Adj x u ∧ G.Adj x v := by
  classical
  have hCard : ({v | v ∈ p.support} : Set V).ncard = p.support.length := by
    have hEq : (↑p.support.toFinset : Set V) = {v | v ∈ p.support} := by ext; simp
    rw [← hEq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hP.support_nodup]
  have hLen := p.length_support
  have hLong : 3 ≤ p.length := by omega
  have hInj {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
      (he : p.getVert i = p.getVert j) : i = j := by
    have he' : p.support.get ⟨i,by omega⟩ = p.support.get ⟨j,by omega⟩ := by
      simpa only [List.get_eq_getElem,Walk.support_getElem_eq_getVert] using he
    exact congrArg Fin.val ((List.nodup_iff_injective_get.mp hP.support_nodup) he')
  obtain ⟨n,hn,he⟩ := List.mem_iff_getElem.mp hx
  have hxEq : p.getVert n = x := (p.support_getElem_eq_getVert hn).symm.trans he
  by_cases h0 : n = 0
  · have he' : a = x := by simpa [h0] using hxEq
    rw [← he']
    have hEdge : G.Adj a (p.getVert 1) := by
      simpa only [Walk.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
    refine ⟨b,p.getVert 1,p.end_mem_support,p.getVert_mem_support _,fun h => ?_,hab,hEdge⟩
    have hn' := hInj (i := p.length) (j := 1) le_rfl (by omega) (p.getVert_length.trans h)
    omega
  by_cases hEnd : n = p.length
  · have he' : b = x := by simpa [hEnd] using hxEq
    rw [← he']
    have hEdge : G.Adj (p.getVert (p.length-1)) b := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p.length),Walk.getVert_length] using
        p.adj_getVert_succ (i := p.length-1) (by omega)
    refine ⟨a,p.getVert (p.length-1),p.start_mem_support,p.getVert_mem_support _,fun h => ?_,hab.symm,hEdge.symm⟩
    have hn' := hInj (i := 0) (j := p.length-1) (by omega) (by omega) (p.getVert_zero.trans h)
    omega
  have hPrev : G.Adj (p.getVert (n-1)) x := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n),hxEq] using
      p.adj_getVert_succ (i := n-1) (by omega)
  have hNext : G.Adj x (p.getVert (n+1)) := hxEq ▸ p.adj_getVert_succ (i := n) (by omega)
  refine ⟨_,_,p.getVert_mem_support _,p.getVert_mem_support _,fun h => ?_,hPrev.symm,hNext⟩
  have hn' := hInj (i := n-1) (j := n+1) (by omega) (by omega) h
  omega

/-- The marked triangle construction needs connectivity only between
marks and between a mark and a cycle. -/
theorem marked_triangle_of_relative_shore_bound (X : Set V) (hX : 18 ≤ X.ncard)
    (hIndependent : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (hBound : ∀ A B : Set V, Disjoint A B → (A ∩ X).Nonempty →
      ((B ∩ X).Nonempty ∨ ∃ C : Set V, 4 ≤ C.ncard ∧ C ⊆ B ∪ (A ∪ B)ᶜ ∧
        ∀ z ∈ C ∩ X, ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ G.Adj u z ∧ G.Adj v z) →
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → 3 ≤ (A ∪ B)ᶜ.ncard) :
    ∃ (M : MinorModel (clique 3) G) (r : Fin 3 → V),
      (∀ i, r i ∈ X ∩ M.bag i) ∧ 3 ≤ (X \ ⋃ i, M.bag i).ncard := by
  obtain ⟨a,ha⟩ := (Set.ncard_pos).mp (by omega : 0 < X.ncard)
  have hOne : ({a} : Set V).ncard < X.ncard := by simp; omega
  obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_ncard_lt_ncard hOne
  have hOneWay : a ≠ b := (show b ≠ a from hba).symm
  obtain ⟨P,hP,hLong,hMeet⟩ := three_arms_between_marks
    (fun A B hd hA hB => hBound A B hd hA (Or.inl hB)) hOneWay ha hb (hIndependent a ha b hb)
  obtain ⟨z,w,hw,hPath,hSize,hOmitted⟩ := marked_cycle_of_three_arms P hP hLong hMeet X hX
  have hNext : ∀ z ∈ {x | x ∈ w.support} ∩ X, ∃ u ∈ w.support, ∃ v ∈ w.support,
      u ≠ v ∧ G.Adj u z ∧ G.Adj v z := by
    intro z hz
    obtain ⟨u,v,hu,hv,hne,hzu,hzv⟩ := closed_path_has_two_neighbours w hPath hw hSize hz.1
    exact ⟨u,hu,v,hv,hne,hzu.symm,hzv.symm⟩
  have hPaths := cycle_linkage_of_shore_bound (G := G) ((by decide : 3 ≤ 6).trans hOmitted)
    (fun A B hd hA hC => hBound A B hd hA (Or.inr ⟨_,hSize,hC,hNext⟩))
  exact marked_triangle_of_cycle_linkage w hw hPath X hOmitted hPaths

/-- A shortest path between distinct marks has no other marks. Splitting
off its first vertex yields two adjacent marked bags and four unused marks. -/
theorem marked_edge_with_spare_roots (hConn : G.Connected) (X : Set V)
    (hX : 6 ≤ X.ncard) :
    ∃ (M : MinorModel (clique 2) G) (r : Fin 2 → V),
      (∀ i, r i ∈ X ∩ M.bag i) ∧ 4 ≤ (X \ ⋃ i, M.bag i).ncard := by
  classical
  obtain ⟨a,ha⟩ := (Set.ncard_pos).mp (by omega : 0 < X.ncard)
  obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_ncard_lt_ncard
    (show ({a} : Set V).ncard < X.ncard by simp; omega)
  let ok (n : ℕ) := ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧
    ∃ p : G.Walk u v, p.IsPath ∧ p.length = n
  obtain ⟨w,hw⟩ := hConn.exists_isPath a b
  have he : ∃ n, ok n := ⟨w.length,a,ha,b,hb,(show b ≠ a from hba).symm,w,hw,rfl⟩
  obtain ⟨u,hu,v,hv,huv,p,hp,hLen⟩ := Nat.find_spec he
  have hOnly (x : V) (hx : x ∈ X) (hpX : x ∈ p.support) : x = u ∨ x = v := by
    by_contra! hn
    have hShort := p.length_takeUntil_lt_length hpX hn.2
    have hOK : ok (p.takeUntil x hpX).length :=
      ⟨u,hu,x,hx,hn.1.symm,p.takeUntil x hpX,hp.takeUntil hpX,rfl⟩
    exact (Nat.find_min' he hOK).not_gt (hLen ▸ hShort)
  have hpN : ¬ p.Nil := Walk.not_nil_of_ne huv
  have hNoTail : u ∉ p.tail.support := by
    have h := hp.support_nodup
    rw [← p.cons_support_tail hpN,List.nodup_cons] at h
    exact h.1
  let B : Fin 2 → Set V := ![{u}, {x | x ∈ p.tail.support}]
  have hDisj : Disjoint (B 0) (B 1) := Set.disjoint_left.2 (by
    intro x hx hy
    have he : x = u := hx
    change x ∈ p.tail.support at hy
    exact hNoTail (he ▸ hy))
  have hConn0 : (G.induce (B 0)).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨u,rfl⟩,?_⟩
    rintro ⟨x,hx⟩
    have he : x = u := hx
    subst x
    exact Reachable.rfl
  let M : MinorModel (clique 2) G := {
    bag := B
    connected := by
      intro i
      fin_cases i
      · exact hConn0
      · exact p.tail.connected_induce_support
    disjoint := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact hDisj
      · exact hDisj.symm
    contact := by
      intro i j h
      have hne := h.ne
      fin_cases i <;> fin_cases j <;> simp at hne
      · exact ⟨u,rfl,p.snd,p.tail.start_mem_support,p.adj_snd hpN⟩
      · exact ⟨p.snd,p.tail.start_mem_support,u,rfl,(p.adj_snd hpN).symm⟩ }
  refine ⟨M,![u,v],?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨hu,rfl⟩
    · exact ⟨hv,p.tail.end_mem_support⟩
  let Y := X \ ({u,v} : Set V)
  have hY : 4 ≤ Y.ncard := by
    have hPair := ncard_pair huv
    have hSum := ncard_le_ncard_sdiff_add_ncard X ({u,v} : Set V)
    change X.ncard ≤ Y.ncard + _ at hSum
    omega
  refine hY.trans (ncard_le_ncard ?_)
  intro x hx
  refine ⟨hx.1,fun h => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  fin_cases i
  · exact hx.2 (Or.inl hi)
  · have hTail : x ∈ p.tail.support := hi
    have hxP : x ∈ p.support :=
      p.cons_support_tail hpN ▸ List.mem_cons_of_mem _ hTail
    exact hx.2 (hOnly x hx.1 hxP)

theorem marked_single_with_spare_roots (X : Set V) (hX : 6 ≤ X.ncard) :
    ∃ (M : MinorModel (clique 1) G) (r : Fin 1 → V),
      (∀ i, r i ∈ X ∩ M.bag i) ∧ 5 ≤ (X \ ⋃ i, M.bag i).ncard := by
  obtain ⟨a,ha⟩ := (Set.ncard_pos).mp (by omega : 0 < X.ncard)
  have hConn : (G.induce {a}).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨a,rfl⟩,?_⟩
    rintro ⟨x,hx⟩
    have he : x = a := hx
    subst x
    exact Reachable.rfl
  let M : MinorModel (clique 1) G :=
    { bag := fun _ => {a}
      connected := fun _ => hConn
      disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim
      contact := fun {i j} h => (h.ne (Subsingleton.elim i j)).elim }
  refine ⟨M,fun _ => a,fun _ => ⟨ha,rfl⟩,?_⟩
  have hEq : (⋃ i, M.bag i) = ({a} : Set V) := by
    ext x
    simp [M]
  rw [hEq]
  have hSum := ncard_le_ncard_sdiff_add_ncard X ({a} : Set V)
  rw [ncard_singleton] at hSum
  omega

omit [Finite V] in
/-- Complete a model whose bags touch every apex by adjoining one spare
bag to each apex except the last. Every spare bag also touches every apex. -/
theorem complete_minor_of_spare_bags {k l : ℕ} (M : MinorModel (clique k) G)
    (S : Fin l → Set V) (hS : ∀ i, (G.induce (S i)).Connected)
    (hDisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hMiss : ∀ i j, Disjoint (M.bag i) (S j)) (apex : Fin (l+1) ↪ V)
    (hApexM : ∀ i j, apex j ∉ M.bag i) (hApexS : ∀ i j, apex j ∉ S i)
    (hModelAdj : ∀ i j, ∃ x ∈ M.bag i, G.Adj x (apex j))
    (hSpareAdj : ∀ i j, ∃ x ∈ S i, G.Adj x (apex j)) :
    IsMinor (clique (k+(l+1))) G := by
  let C : Fin (l+1) → Set V := Fin.lastCases ∅ S
  let B (i : Fin (l+1)) := insert (apex i) (C i)
  have hApexB (i : Fin (l+1)) : apex i ∈ B i := Or.inl rfl
  have hOuterConn (i : Fin (l+1)) : (G.induce (B i)).Connected := by
    induction i using Fin.lastCases with
    | last =>
      change (G.induce (insert _ (Fin.lastCases ∅ S (Fin.last l)))).Connected
      rw [Fin.lastCases_last,insert_empty_eq]
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨_,rfl⟩,?_⟩
      rintro ⟨x,hx⟩
      have hx' : x = apex (Fin.last l) := hx
      subst x
      exact Reachable.rfl
    | cast i =>
      change (G.induce (insert _ (Fin.lastCases ∅ S i.castSucc))).Connected
      rw [Fin.lastCases_castSucc]
      obtain ⟨x,hx,hAdj⟩ := hSpareAdj i i.castSucc
      have hSet : S i ∪ {x, apex i.castSucc} = insert (apex i.castSucc) (S i) := by
        ext z
        constructor
        · rintro (h | rfl | rfl)
          · exact Or.inr h
          · exact Or.inr hx
          · exact Or.inl rfl
        · rintro (rfl | h)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl h
      rw [← hSet]
      exact induce_union_connected (hS i).preconnected
        (induce_pair_connected_of_adj hAdj).preconnected ⟨x,hx,Or.inl rfl⟩
  have hCDisj : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    induction i using Fin.lastCases with
    | last => simp only [C,Fin.lastCases_last,empty_disjoint]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp only [C,Fin.lastCases_last,disjoint_empty]
      | cast j => simpa only [C,Fin.lastCases_castSucc] using hDisj (fun h => hij (congrArg Fin.castSucc h))
  have hApexC (i j : Fin (l+1)) : apex j ∉ C i := by
    induction i using Fin.lastCases with
    | last =>
      intro he
      simp only [C,Fin.lastCases_last,mem_empty_iff_false] at he
    | cast i => simpa only [C,Fin.lastCases_castSucc] using hApexS i j
  have hOuterDisj : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ (rfl | hx) (he | hy)
    · exact hij (apex.injective he)
    · exact hApexC j i hy
    · exact hApexC i j (he ▸ hx)
    · exact Set.disjoint_left.mp (hCDisj hij) hx hy
  have hMarkOuter (i : Fin k) (j : Fin (l+1)) : Disjoint (M.bag i) (B j) := by
    refine Set.disjoint_left.2 ?_
    rintro x hx (rfl | hy)
    · exact hApexM i j hx
    · induction j using Fin.lastCases with
      | last => simp only [C,Fin.lastCases_last,mem_empty_iff_false] at hy
      | cast j =>
        exact Set.disjoint_left.mp (hMiss i j) hx (by simpa only [C,Fin.lastCases_castSucc] using hy)
  have spare (i j : Fin (l+1)) (hi : i ≠ Fin.last l) : ∃ x ∈ C i, G.Adj x (apex j) := by
    induction i using Fin.lastCases with
    | last => exact (hi rfl).elim
    | cast i => simpa only [C,Fin.lastCases_castSucc] using hSpareAdj i j
  let N : MinorModel (clique (l+1)) G := {
    bag := B
    connected := hOuterConn
    disjoint := hOuterDisj
    contact := by
      intro i j h
      by_cases he : i = Fin.last l
      · obtain ⟨x,hx,hAdj⟩ := spare j i (fun he' => h.ne (he.trans he'.symm))
        exact ⟨apex i,hApexB i,x,Or.inr hx,hAdj.symm⟩
      · obtain ⟨x,hx,hAdj⟩ := spare i j he
        exact ⟨x,Or.inr hx,apex j,hApexB j,hAdj⟩ }
  refine ⟨M.joinCliques N hMarkOuter (fun i j => ?_)⟩
  obtain ⟨x,hx,hAdj⟩ := hModelAdj i j
  exact ⟨x,hx,apex j,hApexB j,hAdj⟩

end Paper2.Surfaces
