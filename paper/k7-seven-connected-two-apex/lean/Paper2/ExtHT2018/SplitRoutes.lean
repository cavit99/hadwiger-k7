module

public import Paper2.ExtHT2018.TriangleRim

/-! Extracting an additional vertex split from routes at two incident segments. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}
variable (M : Subdivision F G)

private theorem exterior_internal {a b : U} (hab : F.Adj a b) (E : Set (Sym2 U))
    (he : s(a,b) ∈ E) {x : V} (hx : x ∈ (M.path hab).support)
    (ha : x ≠ M.branch a) (hb : x ≠ M.branch b) :
    x ∉ ((M.restrictEdges (deleteEdges_le E)).image ⊤).verts := by
  rintro (⟨z,_,rfl⟩ | ⟨u,v,h,hz⟩)
  · exact (M.no_inner_branch hab z hx).elim (fun e => ha (congrArg M.branch e))
      (fun e => hb (congrArg M.branch e))
  · have hu := (deleteEdges_adj.mp ((⊤ : (F.deleteEdges E).Subgraph).adj_sub h))
    have hne : s(a,b) ≠ s(u,v) := fun h => hu.2 (h ▸ he)
    obtain ⟨w,hw,hw',_⟩ := M.disjoint_paths hab hu.1 hne x hx hz
    exact hw'.elim (fun e => ha (hw.trans (congrArg M.branch e)))
      (fun e => hb (hw.trans (congrArg M.branch e)))

private theorem support_prefix_mem {x y : V} (p : G.Walk x y) (hx : x ≠ y)
    {z : V} (hz : z ∈ p.dropLast.support) : z ∈ p.support := by
  rw [← p.support_dropLast_concat (Walk.not_nil_of_ne hx)]
  exact List.mem_append_left _ hz

private theorem support_prefix_ne_end {x y : V} (p : G.Walk x y) (hp : p.IsPath) (hx : x ≠ y)
    {z : V} (hz : z ∈ p.dropLast.support) : z ≠ y := by
  have hN := hp.support_nodup
  rw [← p.support_dropLast_concat (Walk.not_nil_of_ne hx), List.nodup_append'] at hN
  exact fun he => hN.2.2 hz (he.symm ▸ List.mem_singleton_self y)

private theorem drop_excludes_start [DecidableEq V] {x y z : V} (p : G.Walk x y) (hp : p.IsPath)
    (hz : z ∈ p.support) (hne : z ≠ x) : x ∉ (p.dropUntil z hz).support := by
  intro hx
  have hx' : x ∈ (p.dropUntil z hz).support.tail := by
    rw [← (p.dropUntil z hz).cons_map_snd_darts, List.mem_cons] at hx
    rw [← (p.dropUntil z hz).map_snd_darts]
    exact hx.resolve_left hne.symm
  have hn := hp.support_nodup
  rw [← p.take_spec hz, Walk.support_append, List.nodup_append'] at hn
  exact hn.2.2 (p.takeUntil z hz).start_mem_support hx'

private theorem take_excludes_end [DecidableEq V] {x y z : V} (p : G.Walk x y) (hp : p.IsPath)
    (hz : z ∈ p.support) (hne : z ≠ y) : y ∉ (p.takeUntil z hz).support := by
  intro hy
  have hy' : y ∈ (p.dropUntil z hz).support.tail :=
    Walk.end_mem_tail_support_of_ne hne (p.dropUntil z hz)
  have hn := hp.support_nodup
  rw [← p.take_spec hz, Walk.support_append, List.nodup_append'] at hn
  exact hn.2.2 hy hy'

/-- Three routes from a common point can supply the two transferred
contacts and the split edge. The old model uses the segments other than
the two whose contacts are transferred. -/
theorem split_minor_of_three_routes [Finite U] {a b c : U} (hab : F.Adj a b)
    (hac : F.Adj a c) (hbc : b ≠ c) (hdeg : 4 ≤ (F.neighborSet a).ncard)
    {x : V} (ha : x ≠ M.branch a) (hb : x ≠ M.branch b) (hc : x ≠ M.branch c)
    (p : G.Walk x (M.branch a)) (q : G.Walk x (M.branch b)) (r : G.Walk x (M.branch c))
    (hclean : ∀ y, y ∈ p.dropLast.support ∨ y ∈ q.dropLast.support ∨ y ∈ r.dropLast.support →
      y ∉ ((M.restrictEdges (deleteEdges_le {s(a,b),s(a,c)})).image ⊤).verts) :
    ∃ S : Split F a, S.first = {b,c} ∧ IsMinor S.graph G := by
  classical
  let E : Set (Sym2 U) := {s(a,b),s(a,c)}
  let M' := M.restrictEdges (deleteEdges_le E)
  obtain ⟨N,hN⟩ := M'.exists_minorModel
  have hsub : ({b,c} : Set U) ⊆ F.neighborSet a := by
    rintro z (rfl | rfl)
    · exact hab
    · exact hac
  have hcard : ({b,c} : Set U).ncard = 2 := Set.ncard_pair hbc
  let S : Split F a := ⟨{b,c},hsub,hcard.ge,by
    have he := Set.ncard_sdiff_add_ncard_of_subset hsub
    omega⟩
  let A : Set V := {y | y ∈ p.dropLast.support}
  let B : Set V := {y | y ∈ q.dropLast.support}
  let C : Set V := {y | y ∈ r.dropLast.support}
  let K := A ∪ (B ∪ C)
  have hconn : (G.induce K).Connected :=
    induce_union_connected p.dropLast.connected_induce_support.preconnected
      (induce_union_connected q.dropLast.connected_induce_support.preconnected
        r.dropLast.connected_induce_support.preconnected
        ⟨x,q.dropLast.start_mem_support,r.dropLast.start_mem_support⟩).preconnected
      ⟨x,p.dropLast.start_mem_support,Or.inl q.dropLast.start_mem_support⟩
  have hdisj (i : U) : Disjoint K (N.bag i) :=
    Set.disjoint_left.mpr (fun z hz hn => hclean z hz ((hN i).2 hn))
  let bag : Option U → Set V
    | none => N.bag a
    | some u => if u = a then K else N.bag u
  have hSome : bag (some a) = K := by simp [bag]
  have hKeep {u : U} (hn : u ≠ a) : bag (some u) = N.bag u := by simp [bag,hn]
  have hKeepEndpoint {u v : U} (he : s(u,v) ∉ E) : bag (S.endpoint u v) = N.bag u := by
    by_cases hn : u = a
    · subst u
      have hv : v ∉ S.first := by
        rintro (rfl | rfl)
        · exact he (Or.inl rfl)
        · exact he (Or.inr rfl)
      rw [show S.endpoint a v = none from ite_eq_left ⟨rfl,hv⟩]
    · rw [S.endpoint_of_ne hn,hKeep hn]
  have meet_a : ∃ z ∈ bag (some a), ∃ y ∈ bag none, G.Adj z y :=
    ⟨p.penultimate,hSome.symm ▸ (show p.penultimate ∈ K from
        Or.inl (p.dropLast.end_mem_support)),
      M.branch a,(hN a).1,p.adj_penultimate (Walk.not_nil_of_ne ha)⟩
  have meet_b : ∃ z ∈ bag (some a), ∃ y ∈ bag (some b), G.Adj z y :=
    ⟨q.penultimate,hSome.symm ▸ (show q.penultimate ∈ K from
        Or.inr (Or.inl (q.dropLast.end_mem_support))),
      M.branch b,(hKeep hab.ne.symm).symm ▸ (hN b).1,q.adj_penultimate (Walk.not_nil_of_ne hb)⟩
  have meet_c : ∃ z ∈ bag (some a), ∃ y ∈ bag (some c), G.Adj z y :=
    ⟨r.penultimate,hSome.symm ▸ (show r.penultimate ∈ K from
        Or.inr (Or.inr (r.dropLast.end_mem_support))),
      M.branch c,(hKeep hac.ne.symm).symm ▸ (hN c).1,r.adj_penultimate (Walk.not_nil_of_ne hc)⟩
  have old {u v : U} (h : F.Adj u v) :
      ∃ x ∈ bag (S.endpoint u v), ∃ y ∈ bag (S.endpoint v u), G.Adj x y := by
    by_cases he : s(u,v) ∈ E
    · rcases he with he | he
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rw [S.endpoint_of_first (Or.inl rfl),S.endpoint_of_ne hab.ne.symm]
          exact meet_b
        · rw [S.endpoint_of_ne hab.ne.symm,S.endpoint_of_first (Or.inl rfl)]
          obtain ⟨x,hx,y,hy,h⟩ := meet_b
          exact ⟨y,hy,x,hx,h.symm⟩
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rw [S.endpoint_of_first (Or.inr rfl),S.endpoint_of_ne hac.ne.symm]
          exact meet_c
        · rw [S.endpoint_of_ne hac.ne.symm,S.endpoint_of_first (Or.inr rfl)]
          obtain ⟨x,hx,y,hy,h⟩ := meet_c
          exact ⟨y,hy,x,hx,h.symm⟩
    · rw [hKeepEndpoint he,hKeepEndpoint (fun e => he (Sym2.eq_swap ▸ e))]
      exact N.contact (deleteEdges_adj.mpr ⟨h,he⟩)
  refine ⟨S,rfl,⟨⟨bag,?_ ,?_,?_⟩⟩⟩
  · intro u
    cases u with
    | none => exact N.connected a
    | some u =>
      by_cases h : u = a
      · subst u
        rw [hSome]
        exact hconn
      · rw [hKeep h]
        exact N.connected u
  · intro u v huv
    cases u with
    | none =>
      cases v with
      | none => exact (huv rfl).elim
      | some v =>
        by_cases h : v = a
        · subst v
          simpa only [hSome] using (hdisj a).symm
        · rw [hKeep h]
          exact N.disjoint (Ne.symm h)
    | some u =>
      cases v with
      | none =>
        by_cases h : u = a
        · subst u
          simpa only [hSome] using hdisj a
        · rw [hKeep h]
          exact N.disjoint h
      | some v =>
        by_cases hu : u = a
        · subst u
          rw [hSome,hKeep (fun h => huv (congrArg some h.symm))]
          exact hdisj v
        · by_cases hv : v = a
          · subst v
            rw [hKeep hu,hSome]
            exact (hdisj u).symm
          · rw [hKeep hu,hKeep hv]
            exact N.disjoint (fun h => huv (congrArg some h))
  · intro u v h
    rcases h with (h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩) | ⟨_,⟨s,t,hst,rfl,rfl⟩ | ⟨s,t,hst,rfl,rfl⟩⟩
    · exact h.elim
    · exact meet_a
    · obtain ⟨x,hx,y,hy,hxy⟩ := meet_a
      exact ⟨y,hy,x,hx,hxy.symm⟩
    · exact old hst
    · obtain ⟨x,hx,y,hy,hxy⟩ := old hst
      exact ⟨y,hy,x,hx,hxy.symm⟩

/-- A clean walk from the interior of one segment to the next segment,
away from their common branch vertex, permits a split at that branch.
The other foot can be the far end of the second segment. -/
theorem split_minor_of_adjacent_segments [Finite U] {a b c : U} (hab : F.Adj a b)
    (hac : F.Adj a c) (hbc : b ≠ c) (hdeg : 4 ≤ (F.neighborSet a).ncard)
    {x y : V} (hx : x ∈ (M.path hab).support) (hxa : x ≠ M.branch a) (hxb : x ≠ M.branch b)
    (hy : y ∈ (M.path hac).support) (hya : y ≠ M.branch a)
    (p : G.Walk x y)
    (hclean : ∀ z ∈ p.dropLast.support, z ∈ (M.image ⊤).verts → z = x) :
    ∃ S : Split F a, S.first = {b,c} ∧ IsMinor S.graph G := by
  classical
  have hn : s(a,b) ≠ s(a,c) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_,h⟩ | ⟨h,_⟩
    · exact hbc h
    · exact hac.ne h
  have hxy : x ≠ y := by
    rintro rfl
    obtain ⟨w,hw,h',_⟩ := M.disjoint_paths hab hac hn x hx hy
    exact h'.elim (fun h => hxa (hw.trans (congrArg M.branch h)))
      (fun h => hxb (hw.trans (congrArg M.branch h)))
  have hxc : x ≠ M.branch c := by
    intro h
    rcases M.no_inner_branch hab c (h ▸ hx) with h | h
    · exact hac.ne h.symm
    · exact hbc h.symm
  let E : Set (Sym2 U) := {s(a,b),s(a,c)}
  let M' := M.restrictEdges (deleteEdges_le E)
  let u := (M.path hab).takeUntil x hx
  let v := (M.path hab).dropUntil x hx
  let w := (M.path hac).dropUntil y hy
  have hext : (M'.image ⊤).verts ⊆ (M.image ⊤).verts := by
    rintro z (⟨t,_,rfl⟩ | ⟨s,t,h,hz⟩)
    · exact Or.inl ⟨t,trivial,rfl⟩
    · exact Or.inr ⟨s,t,(deleteEdges_le E) h,hz⟩
  have hcutA z (hz : z ∈ u.reverse.dropLast.support) : z ∉ (M'.image ⊤).verts := by
    have hp := (M.isPath hab).takeUntil hx
    apply M.exterior_internal hab E (Or.inl rfl)
    · exact (M.path hab).support_takeUntil_subset_support hx
        (by simpa [Walk.support_reverse] using support_prefix_mem u.reverse hxa hz)
    · exact support_prefix_ne_end u.reverse hp.reverse hxa hz
    · intro he
      have hzu : z ∈ u.support := by
        simpa only [Walk.support_reverse, List.mem_reverse] using support_prefix_mem u.reverse hxa hz
      exact take_excludes_end (M.path hab) (M.isPath hab) hx hxb
        ((congrArg (fun t : V => t ∈ u.support) he).mp hzu)
  have hcutB z (hz : z ∈ v.dropLast.support) : z ∉ (M'.image ⊤).verts := by
    apply M.exterior_internal hab E (Or.inl rfl)
      ((M.path hab).support_dropUntil_subset_support hx (support_prefix_mem v hxb hz))
    · intro he
      exact drop_excludes_start (M.path hab) (M.isPath hab) hx hxa
        ((congrArg (fun t : V => t ∈ v.support) he).mp (support_prefix_mem v hxb hz))
    · exact support_prefix_ne_end v ((M.isPath hab).dropUntil hx) hxb hz
  have hoff z (hz : z ∈ p.dropLast.support) : z ∉ (M'.image ⊤).verts := by
    intro hc
    have he := hclean z hz (hext hc)
    exact M.exterior_internal hab E (Or.inl rfl) hx hxa hxb (he ▸ hc)
  have hcutC z (hz : z ∈ (p.append w).dropLast.support) : z ∉ (M'.image ⊤).verts := by
    by_cases hne : y = M.branch c
    · subst y
      have hw : w = .nil := (Walk.isPath_iff_nil.mp ((M.isPath hac).dropUntil hy)).eq_nil
      rw [hw,Walk.append_nil] at hz
      exact hoff z hz
    · have hEq : (p.append w).dropLast.support = p.dropLast.support ++ w.dropLast.support := by
        rw [Walk.support_dropLast (Walk.not_nil_of_ne hxc), Subdivision.support_dropLast_append,
          ← Walk.support_dropLast (Walk.not_nil_of_ne hxy), ← Walk.support_dropLast (Walk.not_nil_of_ne hne)]
      rw [hEq,List.mem_append] at hz
      rcases hz with hz | hz
      · exact hoff z hz
      · apply M.exterior_internal hac E (Or.inr rfl)
          ((M.path hac).support_dropUntil_subset_support hy (support_prefix_mem w hne hz))
        · intro he
          exact drop_excludes_start (M.path hac) (M.isPath hac) hy hya
            ((congrArg (fun t : V => t ∈ w.support) he).mp (support_prefix_mem w hne hz))
        · exact support_prefix_ne_end w ((M.isPath hac).dropUntil hy) hne hz
  exact M.split_minor_of_three_routes hab hac hbc hdeg hxa hxb hxc u.reverse v (p.append w)
    (fun z h => h.elim (hcutA z) (fun h => h.elim (hcutB z) (hcutC z)))

/-- Two legs of a weakly free cross based at two segments through a
branch vertex of degree at least four give a split minor. The alternating
order is unnecessary once both legs run between the two segments and
neither leg uses the common branch vertex. -/
theorem split_minor_of_cross_at_large_branch [Finite U] {a b c : U} (hab : F.Adj a b)
    (hac : F.Adj a c) (hbc : b ≠ c) (hdeg : 4 ≤ (F.neighborSet a).ncard)
    {x₁ x₂ y₁ y₂ : V} (hx : x₁ ≠ x₂)
    (hx₁ : x₁ ∈ (M.path hab).support) (hx₂ : x₂ ∈ (M.path hab).support)
    (hy₁ : y₁ ∈ (M.path hac).support) (hy₂ : y₂ ∈ (M.path hac).support)
    (hxa₁ : x₁ ≠ M.branch a) (hxa₂ : x₂ ≠ M.branch a)
    (hya₁ : y₁ ≠ M.branch a) (hya₂ : y₂ ≠ M.branch a)
    (p : G.Walk x₁ y₁) (q : G.Walk x₂ y₂)
    (hp : ∀ z ∈ p.dropLast.support, z ∈ (M.image ⊤).verts → z = x₁)
    (hq : ∀ z ∈ q.dropLast.support, z ∈ (M.image ⊤).verts → z = x₂) :
    ∃ S : Split F a, S.first = {b,c} ∧ IsMinor S.graph G := by
  by_cases hb : x₁ = M.branch b
  · exact M.split_minor_of_adjacent_segments hab hac hbc hdeg hx₂ hxa₂
      (fun e => hx (hb.trans e.symm)) hy₂ hya₂ q hq
  · exact M.split_minor_of_adjacent_segments hab hac hbc hdeg hx₁ hxa₁ hb hy₁ hya₁ p hp

end Paper2.Surfaces.HegdeThomas.Subdivision
