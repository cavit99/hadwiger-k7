module

public import Paper2.ExtHT2018.CubicCross
public import Paper2.ExtHT2018.Reroute

/-! Rerouting at the shared endpoint of two facial segments. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

private theorem append_isPath_of_clean {x y z : V} (p : G.Walk x y) (q : G.Walk y z)
    (hp : p.IsPath) (hq : q.IsPath) (hne : y ≠ z)
    (hMeet : ∀ t ∈ p.support, t ∈ q.support → t = y) : (p.append q).IsPath := by
  have htail : y ∉ q.support.tail := by
    have hn := hq.support_nodup
    rw [← Walk.cons_support_tail (Walk.not_nil_of_ne hne),List.nodup_cons] at hn
    rw [q.support_tail_of_not_nil (Walk.not_nil_of_ne hne)] at hn
    exact hn.1
  refine (Walk.isPath_append p q).mpr ⟨hp,hq.tail,?_⟩
  intro t ht ht'
  exact htail (hMeet t ht (List.mem_of_mem_tail ht') ▸ ht')

/-- When an arm and the second leg both meet the next segment in order,
rerouting the first leg turns them into a two-segment cross. The shared
branch then yields a split or a cubic twin minor. -/
theorem split_or_cubicTwin_of_cross_arm_at_endpoint [Finite U] (M : Subdivision F G)
    {a b c : U} (hab : F.Adj a b) (hac : F.Adj a c) (hbc : b ≠ c)
    (hdeg : 3 ≤ (F.neighborSet a).ncard)
    {x k l z w : V}
    (p₀ : G.Walk (M.branch a) k) (p₁ : G.Walk k x) (p₂ : G.Walk x (M.branch b))
    (q₀ : G.Walk (M.branch a) l) (q₁ : G.Walk l z) (q₂ : G.Walk z (M.branch c))
    (hP : (p₀.append p₁).append p₂ = M.path hab) (hQ : (q₀.append q₁).append q₂ = M.path hac)
    (hAk : M.branch a ≠ k) (hkx : k ≠ x) (hAl : M.branch a ≠ l) (hlz : l ≠ z)
    (p : G.Walk x (M.branch a)) (q : G.Walk k l) (r : G.Walk w z)
    (hp : p.IsPath) (hq : q.IsPath) (hr : r.IsPath)
    (hw : w ∈ p.support) (hw₀ : w ∉ (M.image ⊤).verts)
    (hdPQ : p.support.Disjoint q.support) (hdRQ : r.support.Disjoint q.support)
    (hpOld : ∀ t ∈ p.support, t ∈ (M.image ⊤).verts → t = x ∨ t = M.branch a)
    (hqOld : ∀ t ∈ q.support, t ∈ (M.image ⊤).verts → t = k ∨ t = l)
    (hrOld : ∀ t ∈ r.support, t ∈ (M.image ⊤).verts → t = z)
    (hrP : ∀ t ∈ r.support, t ∈ p.support → t = w) :
    (∃ S : Split F a, IsMinor S.graph G) ∨
      (F.neighborSet a).ncard = 3 ∧ IsMinor (cubicTwin F a) G := by
  classical
  let A := M.branch a
  let E := M.path hab
  let K := M.path hac
  have hSeg {u v : U} (f : F.Adj u v) {t : V} (ht : t ∈ (M.path f).support) :
      t ∈ (M.image ⊤).verts := Or.inr ⟨u,v,f,ht⟩
  have hp₁ {t : V} (ht : t ∈ p₁.support) : t ∈ E.support := by
    rw [show E = (p₀.append p₁).append p₂ from hP.symm,Walk.mem_support_append_iff,Walk.mem_support_append_iff]
    exact Or.inl (Or.inr ht)
  have hp₂ {t : V} (ht : t ∈ p₂.support) : t ∈ E.support := by
    rw [show E = (p₀.append p₁).append p₂ from hP.symm,Walk.mem_support_append_iff]
    exact Or.inr ht
  have hq₁ {t : V} (ht : t ∈ q₁.support) : t ∈ K.support := by
    rw [show K = (q₀.append q₁).append q₂ from hQ.symm,Walk.mem_support_append_iff,Walk.mem_support_append_iff]
    exact Or.inl (Or.inr ht)
  have heP : ((p₀.append p₁).append p₂).IsPath := hP.symm ▸ M.isPath hab
  have hp₁A {t : V} (ht : t ∈ p₁.support) : t ≠ A := by
    intro he
    change t = M.branch a at he
    have h := heP.of_append_left.ne_of_mem_support_of_append hAk
      p₀.start_mem_support (he ▸ ht)
    exact h rfl
  have hxA : x ≠ A := hp₁A p₁.end_mem_support
  have hBetween {t : V} (ht : t ∈ p₁.support) (ht' : t ∈ p₂.support) : t = x := by
    by_contra h
    exact heP.ne_of_mem_support_of_append h
      ((Walk.mem_support_append_iff _ _).mpr (Or.inr ht)) ht' rfl
  have hB {t : V} (ht : t ∈ p₁.support) (hn : t ≠ x) : t ≠ M.branch b := by
    intro e
    exact hn (hBetween ht (e.symm ▸ p₂.end_mem_support))
  have hAB : A ∉ p₂.support := by
    intro h
    exact heP.ne_of_mem_support_of_append hxA.symm (p₀.append p₁).start_mem_support h rfl
  have hlK : l ∈ K.support := hq₁ q₁.start_mem_support
  have hzK : z ∈ K.support := hq₁ q₁.end_mem_support
  have hzA : z ≠ A := by
    have h := hQ.symm ▸ M.isPath hac
    intro he
    exact h.of_append_left.ne_of_mem_support_of_append hAl q₀.start_mem_support
      (he ▸ q₁.end_mem_support) rfl
  have hCrossSeg {t : V} (htE : t ∈ E.support) (htK : t ∈ K.support) : t = A := by
    have he : s(a,b) ≠ s(a,c) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_,h'⟩ | ⟨h',_⟩
      · exact hbc h'
      · exact hac.ne h'
    obtain ⟨u,hu,h₁,h₂⟩ := M.disjoint_paths hab hac he t htE htK
    exact hu.trans (congrArg M.branch (h₁.resolve_right (fun h =>
      h₂.elim (fun h' => hab.ne (h'.symm.trans h)) (fun h' => hbc (h.symm.trans h')))))
  have hlE : l ∉ E.support := fun h => hAl (hCrossSeg h hlK).symm
  have hzE : z ∉ E.support := fun h => hzA (hCrossSeg h hzK)
  let new := p.reverse.append p₂
  have hNew : new.IsPath := by
    have meet {t : V} (ht : t ∈ p₂.support) (ht' : t ∈ p.reverse.support) : t = x :=
      (hpOld t (by simpa only [Walk.support_reverse,List.mem_reverse] using ht')
        (hSeg hab (hp₂ ht))).resolve_right (fun h => hAB (by
          change M.branch a ∈ p₂.support
          rw [← h]
          exact ht))
    exact (Walk.isPath_append' p.reverse p₂).mpr ⟨hp.reverse.dropLast,heP.of_append_right,
      fun t ht ht' => by
        have hy' : t ≠ x := fun h => by
          have hn := hp.reverse.support_nodup
          rw [← p.reverse.dropLast_support_concat,List.nodup_append'] at hn
          exact hn.2.2 ht (h.symm ▸ List.mem_singleton_self x)
        exact hy' (meet ht' (List.mem_of_mem_dropLast ht))⟩
  have preserve {t : V} (ht : t ∈ new.support) (htOld : t ∈ (M.image ⊤).verts) : t ∈ E.support := by
    rcases (Walk.mem_support_append_iff _ _).mp ht with ht | ht
    · rcases hpOld t (by simpa only [Walk.support_reverse,List.mem_reverse] using ht) htOld with h | h
      · exact h.symm ▸ hp₂ p₂.start_mem_support
      · exact h.symm ▸ E.start_mem_support
    · exact hp₂ ht
  obtain ⟨N,hBranch,hPath,hOtherPath,hNewGraph,hOther⟩ := M.exists_replaceSegment_exact new hab hNew (by
    intro t ht hh
    rcases hh with ⟨u,rfl⟩ | ⟨u,v,f,hne,htf⟩
    · exact (M.no_inner_branch hab u (preserve ht (Or.inl ⟨u,trivial,rfl⟩))).imp
        (congrArg M.branch) (congrArg M.branch)
    · obtain ⟨u,he,hu,_⟩ := M.disjoint_paths hab f hne.symm t
        (preserve ht (hSeg f htf)) htf
      exact hu.imp (fun h => he.trans (congrArg M.branch h)) (fun h => he.trans (congrArg M.branch h)))
  have hNewOld {t : V} (ht : t ∈ (N.image ⊤).verts) :
      t ∈ (M.image ⊤).verts ∨ t ∈ p.support := by
    rcases ht with ⟨u,_,rfl⟩ | ⟨u,v,f,h⟩
    · exact Or.inl (Or.inl ⟨u,trivial,congrArg (fun f : U ↪ V => f u) hBranch.symm⟩)
    have ht := (Walk.mem_verts_toSubgraph _).mpr h
    by_cases he : s(u,v) = s(a,b)
    · rw [hNewGraph f he] at ht
      have ht' := (Walk.mem_verts_toSubgraph _).mp ht
      rcases (Walk.mem_support_append_iff _ _).mp ht' with ht' | ht'
      · exact Or.inr (by simpa only [Walk.support_reverse,List.mem_reverse] using ht')
      · exact Or.inl (hSeg hab (hp₂ ht'))
    · rw [hOther f he] at ht
      exact Or.inl (hSeg f ((Walk.mem_verts_toSubgraph _).mp ht))
  have gone {t : V} (ht : t ∈ p₁.support) (hn : t ≠ x) : t ∉ (N.image ⊤).verts := by
    rintro (⟨u,_,rfl⟩ | ⟨u,v,f,h⟩)
    · have he := congrArg (fun f : U ↪ V => f u) hBranch
      have hE := hp₁ ht
      rw [he] at hE
      rcases M.no_inner_branch hab u hE with h | h
      · exact hp₁A ht (he.trans (congrArg M.branch h))
      · exact hB ht hn (he.trans (congrArg M.branch h))
    have ht' := (Walk.mem_verts_toSubgraph _).mpr h
    by_cases hf : s(u,v) = s(a,b)
    · rw [hNewGraph f hf] at ht'
      rcases (Walk.mem_support_append_iff _ _).mp ((Walk.mem_verts_toSubgraph _).mp ht') with h | h
      · exact (hpOld t (by simpa only [Walk.support_reverse,List.mem_reverse] using h) (hSeg hab (hp₁ ht))).elim
          hn (hp₁A ht)
      · exact hn (hBetween ht h)
    · rw [hOther f hf] at ht'
      obtain ⟨i,he,h₁,_⟩ := M.disjoint_paths hab f (Ne.symm hf) t (hp₁ ht) ((Walk.mem_verts_toSubgraph _).mp ht')
      exact h₁.elim (fun h => hp₁A ht (he.trans (congrArg M.branch h)))
        (fun h => hB ht hn (he.trans (congrArg M.branch h)))
  let Q := p₁.reverse.append q
  have hQpath : Q.IsPath := append_isPath_of_clean p₁.reverse q heP.of_append_left.of_append_right.reverse hq
    (fun h => hlE (h ▸ hp₁ p₁.start_mem_support)) (by
      intro t ht hqt
      have ht' : t ∈ p₁.support := by simpa only [Walk.support_reverse,List.mem_reverse] using ht
      exact (hqOld t hqt (hSeg hab (hp₁ ht'))).resolve_right (fun h => hlE (h ▸ hp₁ ht')))
  have hQclean : ∀ t ∈ Q.support, t ∈ (N.image ⊤).verts → t = x ∨ t = l := by
    intro t ht htN
    rcases (Walk.mem_support_append_iff _ _).mp ht with ht | ht
    · apply Or.inl
      by_contra hn
      have ht' : t ∈ p₁.support := by simpa only [Walk.support_reverse,List.mem_reverse] using ht
      exact gone ht' hn htN
    · rcases hNewOld htN with htOld | h
      · exact Or.inr ((hqOld t ht htOld).resolve_left (fun h => gone p₁.start_mem_support hkx (h ▸ htN)))
      · exact (hdPQ h ht).elim
  have hRclean : ∀ t ∈ r.support, t ∈ (N.image ⊤).verts → t = w ∨ t = z := by
    intro t ht htN
    exact (hNewOld htN).elim (fun h => Or.inr (hrOld t ht h)) (fun h => Or.inl (hrP t ht h))
  have hRdis : Q.support.Disjoint r.support := by
    intro t ht ht'
    rcases (Walk.mem_support_append_iff _ _).mp ht with ht | ht
    · have h : t ∈ p₁.support := by simpa only [Walk.support_reverse,List.mem_reverse] using ht
      exact hzE ((hrOld t ht' (hSeg hab (hp₁ h))) ▸ hp₁ h)
    · exact hdRQ ht' ht
  let PA := p.reverse.takeUntil w (by simpa only [Walk.support_reverse,List.mem_reverse] using hw)
  let PB := p.reverse.dropUntil w (by simpa only [Walk.support_reverse,List.mem_reverse] using hw)
  have heNew : (PA.append PB).append p₂ = new := by
    dsimp [PA,PB,new]
    rw [Walk.take_spec]
  let ha := congrArg (fun f : U ↪ V => f a) hBranch
  let hb := congrArg (fun f : U ↪ V => f b) hBranch
  let hc := congrArg (fun f : U ↪ V => f c) hBranch
  let n₀ := PA.copy ha.symm rfl
  let n₂ := p₂.copy rfl hb.symm
  let m₀ := q₀.copy ha.symm rfl
  let m₂ := q₂.copy rfl hc.symm
  have hne : s(a,c) ≠ s(a,b) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨_,h'⟩ | ⟨h',_⟩
    · exact hbc h'.symm
    · exact hab.ne h'
  have hNP : (n₀.append PB).append n₂ = N.path hab := by
    change ((PA.copy ha.symm rfl).append PB).append (p₂.copy rfl hb.symm) = N.path hab
    conv_lhs => rw [← Walk.copy_rfl_rfl PB,Walk.append_copy_copy,Walk.append_copy_copy,heNew]
    change (N.path hab).copy ha hb = new at hPath
    rw [← hPath,Walk.copy_copy,Walk.copy_rfl_rfl]
  have hNQ : (m₀.append q₁).append m₂ = N.path hac := by
    change ((q₀.copy ha.symm rfl).append q₁).append (q₂.copy rfl hc.symm) = N.path hac
    conv_lhs => rw [← Walk.copy_rfl_rfl q₁,Walk.append_copy_copy,Walk.append_copy_copy,hQ]
    have hPath := hOtherPath hac hne
    change (N.path hac).copy ha hc = M.path hac at hPath
    rw [← hPath,Walk.copy_copy,Walk.copy_rfl_rfl]
  exact N.split_or_cubicTwin_minor_of_cross_at_branch hab hac hbc hdeg n₀ PB n₂ m₀ q₁ m₂ hNP hNQ
    (fun h => hw₀ (h ▸ Or.inl ⟨a,trivial,ha.symm⟩))
    (fun h => hAl (ha.symm.trans h))
    (fun h => hw₀ (h.symm ▸ hSeg hab (hp₂ p₂.start_mem_support))) hlz
    (fun h => hlE (h ▸ hp₂ p₂.start_mem_support))
    (fun h => hw₀ (h.symm ▸ hSeg hac hzK))
    Q r hQpath hr hRdis hQclean hRclean

end Paper2.Surfaces.HegdeThomas.Subdivision
