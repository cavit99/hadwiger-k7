module

public import Paper2.ExtKNTW18Leaps.VertexMiddleCross
import Paper2.ExtKNTW18Leaps.DiverseLinkage

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

/-- A path meeting a rail only at its end extends to a rail foot
by a coterminal stub. -/
theorem extend_path_to_coterminal_foot {G B P K : Graph V E} {u w x z b : V}
    (hP : IsGraphPathWithEnds G P x z)
    (hK : IsGraphPathWithEnds B K z b) (hB : B ≤ G)
    (hPB : V(P) ∩ V(B) ⊆ {z}) (hb : b = u ∨ b = w) :
    ∃ R, IsGraphPathWithEnds G R x b ∧ V(R) = V(P) ∪ V(K) ∧
      IsCoterminalOn B R u w x b := by
  have hMeet : V(P) ∩ V(K) = {z} := subset_antisymm
    (fun _ h => hPB ⟨h.1,hK.le.vertexSet_mono h.2⟩)
    (singleton_subset_iff.mpr ⟨hP.right_mem,hK.left_mem⟩)
  let R := subgraphUnion G P K
  have hR := hP.subgraphUnion (hK.mono hB) hMeet
  refine ⟨R,hR,rfl,Or.inr ⟨K,z,b,hK,hb,Or.inr rfl,?_,?_⟩⟩
  · exact le_subgraphUnion_right hP.le (hK.le.trans hB)
  · apply subset_antisymm
    · rintro y ⟨(h | h),hyB⟩
      · exact (hPB ⟨h,hyB⟩).symm ▸ hK.left_mem
      · exact h
    · exact fun _ h => ⟨Or.inr h,hK.le.vertexSet_mono h⟩

private theorem tunnel_path_to_far_foot
    {B N R T : Graph V E} {v w x y a b p q : V}
    (hN : IsGraphPathWithEnds S.G N x y)
    (hR : IsGraphPathWithEnds S.G R a x) (hT : IsGraphPathWithEnds S.G T y b)
    (hRco : IsCoterminalOn B R p q a x) (hNB : Disjoint V(N) V(B))
    (hTB : Disjoint V(T) V(B)) (hwB : w ∉ V(B))
    (hvN : v ∉ V(N)) (hvR : v ∉ V(R)) (hvT : v ∉ V(T))
    (hw : w ∈ V(R) ∨ w ∈ V(N) ∨ w ∈ V(T)) :
    ∃ K, v ∉ V(K) ∧ IsGraphPathWithEnds S.G K w b ∧ Disjoint V(K) V(B) := by
  have join {D F : Graph V E} {x y z : V}
      (hD : IsGraphPathWithEnds S.G D x y) (hF : IsGraphPathWithEnds S.G F y z)
      (hDB : Disjoint V(D) V(B)) (hFB : Disjoint V(F) V(B)) (hvD : v ∉ V(D)) (hvF : v ∉ V(F)) :
      ∃ K, v ∉ V(K) ∧ IsGraphPathWithEnds S.G K x z ∧ Disjoint V(K) V(B) := by
    obtain ⟨K,hK,hKs⟩ := Society.exists_path_subset_union_of_paths hD hF
    exact ⟨K,fun h => (hKs h).elim hvD hvF,hK,(hDB.union_left hFB).mono_left hKs⟩
  rcases hw with h | h | h
  · obtain ⟨F,hFR,hF,hFB⟩ := coterminal_subpath_avoiding_border hR.symm (coterminal_swap hRco)
      (disjoint_left.mp hNB hN.left_mem) h hwB
    obtain ⟨J,hvJ,hJ,hJB⟩ := join hF hN hFB hNB (fun h => hvR (hFR.vertexSet_mono h)) hvN
    exact join hJ hT hJB hTB hvJ hvT
  · obtain ⟨F,hFN,_,hF⟩ := hN.exists_subpath h hN.right_mem
    exact join hF hT (hNB.mono_left hFN.vertexSet_mono) hTB (fun h => hvN (hFN.vertexSet_mono h)) hvT
  · obtain ⟨F,hFT,_,hF⟩ := hT.exists_subpath h hT.right_mem
    exact ⟨F,fun h => hvT (hFT.vertexSet_mono h),hF,hTB.mono_left hFT.vertexSet_mono⟩

private theorem closed_arc_split_sublist (Ω : CyclicPerm V) {p u q : V}
    (hp : p ∈ Ω.bar) (hu : u ∈ Ω.bar) (hq : q ∈ Ω.bar) (h : Ω.IsClockwiseSeq [p,u,q]) :
    ([p] ++ Ω.intervalList hp hu ++ [u] ++ Ω.intervalList hu hq ++ [q]).Sublist
      ([p] ++ Ω.intervalList hp hq ++ [q]) := by
  have hpq : p ≠ q := by
    intro e
    exact (List.nodup_cons.mp h.1).1 (by simp [e])
  have h₁ := clockwise_refine_interval_between Ω (A := []) (B := [q]) hp hu h
  have h₂ := clockwise_refine_interval_between Ω (A := [p] ++ Ω.intervalList hp hu)
    (B := []) hu hq (by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h₁)
  have hm : (Ω.intervalList hp hu ++ [u] ++ Ω.intervalList hu hq).Sublist (Ω.intervalList hp hq) :=
    sublist_intervalList_of_clockwise hp hq hpq
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using h₂)
  simpa only [List.append_assoc] using ((List.Sublist.refl [p]).append hm).append (List.Sublist.refl [q])

private theorem singleton_in_initial_closed_arc (Ω : CyclicPerm V) {p u z : V}
    (hp : p ∈ Ω.bar) (hu : u ∈ Ω.bar) (hpu : p ≠ u) (hz : z = p ∨ z ∈ Ω.interval p u) :
    [z].Sublist ([p] ++ Ω.intervalList hp hu) := by
  apply List.singleton_sublist.mpr
  rcases hz with rfl | h
  · simp
  · exact List.mem_append_right _ ((Ω.mem_intervalList_iff hp hu hpu _).mpr h)

private theorem singleton_in_terminal_closed_arc (Ω : CyclicPerm V) {u q z : V}
    (hu : u ∈ Ω.bar) (hq : q ∈ Ω.bar) (huq : u ≠ q) (hz : z ∈ Ω.interval u q ∨ z = q) :
    [z].Sublist (Ω.intervalList hu hq ++ [q]) := by
  apply List.singleton_sublist.mpr
  rcases hz with h | rfl
  · exact List.mem_append_left _ ((Ω.mem_intervalList_iff hu hq huq _).mpr h)
  · simp

private theorem bracketed_closed_arc_order (Ω : CyclicPerm V) {p u q : V}
    {A B : List V} (h : Ω.IsClockwiseSeq [p,u,q])
    (hA : A.Sublist ([p] ++ Ω.intervalList (h.2.1 p (by simp)) (h.2.1 u (by simp))))
    (hB : B.Sublist (Ω.intervalList (h.2.1 u (by simp)) (h.2.1 q (by simp)) ++ [q])) :
    (A ++ [u] ++ B).Sublist
      ([p] ++ Ω.intervalList (h.2.1 p (by simp)) (h.2.1 q (by simp)) ++ [q]) :=
  ((hA.append (List.Sublist.refl [u])).append hB).trans
    (by simpa only [List.append_assoc] using closed_arc_split_sublist Ω _ _ _ h)


/-- An adjacent border stub on either leg of a middle tunnel still
gives a mixed middle cross after releasing the covered rail segment. -/
theorem Leap.no_middle_tunnel_with_adjacent_stubs_after_deletion (L : Leap S 5)
    (hno : ¬ HasSocietyObstruction S)
    {v : V} (hv : v ∈ V(L.path 0)) (hj : L.NoJumpAfterDeleting v)
    {i : Fin 6} (hi : 1 < i) (hi₅ : i < Fin.last 5)
    {r s : Fin 6} (hr : r.val + 1 = i.val) (hs : s.val = i.val + 1)
    {X Y Z Q₀ Q₁ Q₂ : Graph V E} {p q a b x y : V}
    (hp : IsGraphPathWithEnds (L.path i) X (L.left i) p)
    (hm : IsGraphPathWithEnds (L.path i) Y p q)
    (hq : IsGraphPathWithEnds (L.path i) Z q (L.right i))
    (hXY : V(X) ∩ V(Y) = {p}) (hYZ : V(Y) ∩ V(Z) = {q}) (hXZ : Disjoint V(X) V(Z))
    (hQ₀ : IsGraphPathWithEnds (S.deleteBarVertex v).G Q₀ p q)
    (hQ₁ : IsGraphPathWithEnds (S.deleteBarVertex v).G Q₁ a x)
    (hQ₂ : IsGraphPathWithEnds (S.deleteBarVertex v).G Q₂ y b)
    (hQ₀f : Disjoint (V(Q₀) \ {p,q}) L.ordinaryFrame)
    (hQ₁f : V(Q₁) ∩ V(L.path i) ⊆ {x})
    (hQ₂f : V(Q₂) ∩ V(L.path i) ⊆ {y})
    (hQ₁d : Disjoint V(Q₁) V(Q₀)) (hQ₂d : Disjoint V(Q₂) V(Q₀))
    (hx : x ∈ V(Y) \ {p,q}) (hy : y ∈ V(Y) \ {p,q})
    (hQ₁bar : V(Q₁) ∩ S.Ω.bar ⊆ {a}) (hQ₂bar : V(Q₂) ∩ S.Ω.bar ⊆ {b})
    (hQ₁ord : ∀ j, j ≠ 0 → j ≠ i → j ≠ r → Disjoint V(Q₁) V(L.path j))
    (hQ₂ord : ∀ j, j ≠ 0 → j ≠ i → j ≠ s → Disjoint V(Q₂) V(L.path j))
    (hQ₁co : IsCoterminalOn (L.path r) Q₁ (L.left r) (L.right r) a x)
    (hQ₂co : IsCoterminalOn (L.path s) Q₂ (L.left s) (L.right s) y b)
    (hab : a ≠ b)
    (ha : (a = L.left r ∨ a ∈ S.Ω.interval (L.left r) (L.left i)) ∨
      (a ∈ S.Ω.interval (L.right i) (L.right r) ∨ a = L.right r))
    (hb : (b ∈ S.Ω.interval (L.left i) (L.left s) ∨ b = L.left s) ∨
      (b = L.right s ∨ b ∈ S.Ω.interval (L.right s) (L.right i))) : False := by
  have hiN : (1 : ℕ) < i.val := hi
  have hiNb : i.val < 5 := hi₅
  have hir : r < i := by change r.val < i.val; omega
  have his : i < s := by change i.val < s.val; omega
  have hr₁ : (1 : Fin 6) ≤ r := by change 1 ≤ r.val; omega
  have hi₀ : i ≠ 0 := (lt_trans (by decide : (0 : Fin 6) < 1) hi).ne'
  have hr₀ : r ≠ 0 := ((show (0 : Fin 6) < 1 by decide).trans_le hr₁).ne'
  have hs₀ : s ≠ 0 := ((show (0 : Fin 6) < i from Fin.pos_iff_ne_zero.mpr hi₀).trans his).ne'
  have ha' : a ∈ S.Ω.bar := by
    rcases ha with (rfl | h) | (h | rfl)
    · exact (L.bump r).1.2.2.1
    · exact h.1.1
    · exact h.1.1
    · exact (L.bump r).1.2.2.2
  have hb' : b ∈ S.Ω.bar := by
    rcases hb with (h | rfl) | (rfl | h)
    · exact h.1.1
    · exact (L.bump s).1.2.2.1
    · exact (L.bump s).1.2.2.2
    · exact h.1.1
  obtain ⟨J,K,hJb,hKb,hJK,hvJ,_,hJord,hKV⟩ :=
    L.tunnel_reduced_bumps_and_support_after_deletion hi₀ hv hp hm hq hXY hYZ hXZ
      hQ₀ hQ₁ hQ₂ hQ₀f hQ₁f hQ₂f hQ₁d hQ₂d hx hy hQ₁bar hQ₂bar ha' hb' hab
  have hKord (l : Fin 6) (hl : l ≠ 0) (hli : l ≠ i) (hlr : l ≠ r) (hls : l ≠ s) :
      Disjoint V(K) V(L.path l) :=
    (((hQ₁ord l hl hli hlr).union_left ((L.disjoint hli.symm).mono_left hm.le.vertexSet_mono)).union_left
      (hQ₂ord l hl hli hls)).mono_left hKV
  have hUpper : S.Ω.IsClockwiseSeq [L.left r,L.left i,L.left s] :=
    clockwise_map_of_increasing L.clockwise (I := [leapLeft r,leapLeft i,leapLeft s])
      (List.isChain_iff_pairwise.mp (by simpa only [List.isChain_cons_cons,List.isChain_singleton,and_true,
        Fin.lt_def,Leap.left_val] using And.intro hir his))
  have hLower : S.Ω.IsClockwiseSeq [L.right s,L.right i,L.right r] :=
    clockwise_map_of_increasing L.clockwise (I := [leapRight s,leapRight i,leapRight r])
      (List.isChain_iff_pairwise.mp (by
        have hrl := r.isLt
        have hsl := s.isLt
        simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,Fin.lt_def,
          Leap.right_val hi₀,Leap.right_val hr₀,Leap.right_val hs₀]
        omega))
  have left_ne {j l : Fin 6} (hne : j ≠ l) : L.left j ≠ L.left l := by
    intro he
    exact disjoint_left.mp (L.disjoint hne) (L.bump j).1.1.left_mem
      (by change L.left j ∈ V(L.path l); rw [he]; exact (L.bump l).1.1.left_mem)
  have right_ne {j l : Fin 6} (hne : j ≠ l) : L.right j ≠ L.right l := by
    intro he
    exact disjoint_left.mp (L.disjoint hne) (L.bump j).1.1.right_mem
      (by change L.right j ∈ V(L.path l); rw [he]; exact (L.bump l).1.1.right_mem)
  obtain ⟨U,W,hU,hW,hUn,hWn,hcase⟩ :
      ∃ U W : List V,
        U.Sublist ([L.left r] ++ S.Ω.intervalList (L.bump r).1.2.2.1 (L.bump s).1.2.2.1 ++ [L.left s]) ∧
        W.Sublist ([L.right s] ++ S.Ω.intervalList (L.bump s).1.2.2.2 (L.bump r).1.2.2.2 ++ [L.right r]) ∧
        U ≠ [] ∧ W ≠ [] ∧
        ([L.right i,a,L.left i,b] = W ++ U ∨ [b,L.right i,a,L.left i] = W ++ U) := by
    have au := singleton_in_initial_closed_arc S.Ω (z := a) (L.bump r).1.2.2.1 (L.bump i).1.2.2.1
      (left_ne hir.ne)
    have bu := singleton_in_terminal_closed_arc S.Ω (z := b) (L.bump i).1.2.2.1 (L.bump s).1.2.2.1
      (left_ne his.ne)
    have aw := singleton_in_terminal_closed_arc S.Ω (z := a) (L.bump i).1.2.2.2 (L.bump r).1.2.2.2
      (right_ne hir.ne')
    have bw := singleton_in_initial_closed_arc S.Ω (z := b) (L.bump s).1.2.2.2 (L.bump i).1.2.2.2
      (right_ne his.ne')
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact ⟨[a,L.left i,b],[L.right i],bracketed_closed_arc_order S.Ω hUpper (au ha) (bu hb),
        bracketed_closed_arc_order S.Ω hLower (List.nil_sublist _) (List.nil_sublist _),
        by simp,by simp,Or.inl rfl⟩
    · exact ⟨[a,L.left i],[b,L.right i],bracketed_closed_arc_order S.Ω hUpper (au ha) (List.nil_sublist _),
        bracketed_closed_arc_order S.Ω hLower (bw hb) (List.nil_sublist _),
        by simp,by simp,Or.inr rfl⟩
    · exact ⟨[L.left i,b],[L.right i,a],bracketed_closed_arc_order S.Ω hUpper (List.nil_sublist _) (bu hb),
        bracketed_closed_arc_order S.Ω hLower (List.nil_sublist _) (aw ha),
        by simp,by simp,Or.inl rfl⟩
    · exact ⟨[L.left i],[b,L.right i,a],bracketed_closed_arc_order S.Ω hUpper (List.nil_sublist _) (List.nil_sublist _),
        bracketed_closed_arc_order S.Ω hLower (bw hb) (aw ha),
        by simp,by simp,Or.inr rfl⟩
  have feet {t : V} (ht : t ∈ ({a,b,L.right i} : Set V)) :
      t ∈ closedSocietyInterval S.Ω (L.left 1) (L.right 1) ∧
        t ∈ closedSocietyInterval S.Ω (L.right 5) (L.left 5) := by
    apply L.middle_closed_arcs_in_extreme_sides (by decide) hr₁ (hir.trans his)
    apply (hW.append hU).subset
    rcases hcase with h | h
    · rw [← h]
      rcases ht with rfl | rfl | rfl <;> simp
    · rw [← h]
      rcases ht with rfl | rfl | rfl <;> simp
  have strict_of_avoiding_extreme {D : Graph V E} {w : V} (hw : w ∈ V(D)) :
      (Disjoint V(D) V(L.path 1) → w ∈ closedSocietyInterval S.Ω (L.left 1) (L.right 1) →
        w ∈ S.Ω.interval (L.left 1) (L.right 1)) ∧
      (Disjoint V(D) V(L.path 5) → w ∈ closedSocietyInterval S.Ω (L.right 5) (L.left 5) →
        w ∈ S.Ω.interval (L.right 5) (L.left 5)) := by
    constructor
    · intro hd h
      refine h.resolve_left ?_
      rintro (rfl | rfl)
      · exact disjoint_left.mp hd hw (L.bump 1).1.1.left_mem
      · exact disjoint_left.mp hd hw (L.bump 1).1.1.right_mem
    · intro hd h
      refine h.resolve_left ?_
      rintro (rfl | rfl)
      · exact disjoint_left.mp hd hw (L.bump 5).1.1.right_mem
      · exact disjoint_left.mp hd hw (L.bump 5).1.1.left_mem
  have h₁i := hi.ne
  have h₅i := hi₅.ne'
  have hJ₁ := hJord 1 (by decide) h₁i
  have hJ₅ := hJord 5 (by decide) h₅i
  have hJ₀ : Disjoint V(J) V(L.path 0) := by
    apply L.crossing_disjoint_of_middle_access_after_deletion (by decide) hv hj hvJ
    intro t ht _
    obtain ⟨R,hRle,_,hR⟩ := hJb.1.1.exists_subpath ht hJb.1.1.left_mem
    have h := strict_of_avoiding_extreme hJb.1.1.left_mem
    have f := feet (Or.inr (Or.inr rfl))
    exact ⟨⟨_,R,h.1 hJ₁ f.1,hRle,hR,hJ₁.mono_left hRle.vertexSet_mono⟩,
      ⟨_,R,h.2 hJ₅ f.2,hRle,hR,hJ₅.mono_left hRle.vertexSet_mono⟩⟩
  have hK₀ : Disjoint V(K) V(L.path 0) := by
    apply L.crossing_disjoint_of_surviving_middle_access (by decide) hv hj
    intro t ht ht₀
    have hY₀ := (L.disjoint hi₀).mono_left hm.le.vertexSet_mono
    have htLeg : t ∈ V(Q₁) ∨ t ∈ V(Q₂) := by
      rcases hKV ht with (h | h) | h
      · exact Or.inl h
      · exact (disjoint_left.mp hY₀ h ht₀).elim
      · exact Or.inr h
    obtain ⟨N,hNY,_,hN⟩ := hm.exists_subpath hx.1 hy.1
    have hNR := hNY.vertexSet_mono.trans hm.le.vertexSet_mono
    have hvN : v ∉ V(N) := fun h => disjoint_left.mp (L.disjoint hi₀.symm) hv (hNR h)
    have hv₁ : v ∉ V(Q₁) := fun h => (hQ₁.le.vertexSet_mono h).2 rfl
    have hv₂ : v ∉ V(Q₂) := fun h => (hQ₂.le.vertexSet_mono h).2 rfl
    have hle := deleteVertices_le S.G ({v} : Set V)
    have hN' := hN.mono (L.bump i).1.1.le
    have hQ₁' := hQ₁.mono hle
    have hQ₂' := hQ₂.mono hle
    have hQ₂₁ := hQ₂ord 1 (by decide) h₁i (fun e => by have h : s.val = 1 := (congrArg Fin.val e).symm; omega)
    have hQ₁₅ := hQ₁ord 5 (by decide) h₅i (fun e => by have h : r.val = 5 := (congrArg Fin.val e).symm; omega)
    have hQ₁₁ : IsCoterminalOn (L.path 1) Q₁ (L.left 1) (L.right 1) a x := by
      by_cases h : (1 : Fin 6) = r
      · exact h.symm ▸ hQ₁co
      · exact Or.inl (hQ₁ord 1 (by decide) h₁i h)
    have hQ₂₅ : IsCoterminalOn (L.path 5) Q₂ (L.left 5) (L.right 5) y b := by
      by_cases h : (5 : Fin 6) = s
      · exact h.symm ▸ hQ₂co
      · exact Or.inl (hQ₂ord 5 (by decide) h₅i h)
    have ht₁ := disjoint_left.mp (L.disjoint (show (0 : Fin 6) ≠ 1 by decide)) ht₀
    have ht₅ := disjoint_left.mp (L.disjoint (show (0 : Fin 6) ≠ 5 by decide)) ht₀
    obtain ⟨A,hvA,hA,hA₁⟩ := tunnel_path_to_far_foot hN' hQ₁' hQ₂' hQ₁₁
      ((L.disjoint h₁i.symm).mono_left hNR) hQ₂₁ ht₁ hvN hv₁ hv₂
      (htLeg.imp id Or.inr)
    obtain ⟨B,hvB,hB,hB₅⟩ := tunnel_path_to_far_foot hN'.symm hQ₂'.symm hQ₁'.symm
      (coterminal_swap hQ₂₅) ((L.disjoint h₅i.symm).mono_left hNR) hQ₁₅ ht₅ hvN hv₂ hv₁
      (htLeg.symm.imp id Or.inr)
    exact ⟨⟨b,A,(strict_of_avoiding_extreme hQ₂.right_mem).1 hQ₂₁ (feet (Or.inr (Or.inl rfl))).1,hvA,hA,hA₁⟩,
      ⟨a,B,(strict_of_avoiding_extreme hQ₁.left_mem).2 hQ₁₅ (feet (Or.inl rfl)).2,hvB,hB,hB₅⟩⟩
  have rev : IsBump S K b a :=
    ⟨Society.IsOmegaPathWithEnds.symm S hKb.1,hKb.2.trans (pair_comm _ _).subset⟩
  have base : S.Ω.IsClockwiseSeq
      [L.left 0,L.left 1,L.left 2,L.left 3,L.left 4,L.left 5,
        L.right 0,L.right 5,L.right 4,L.right 3,L.right 2,L.right 1] := L.clockwise
  have refine_arcs {A B C : List V}
      (h : S.Ω.IsClockwiseSeq (A ++ [L.left r,L.left s] ++ B ++ [L.right s,L.right r] ++ C)) :
      S.Ω.IsClockwiseSeq (A ++ U ++ B ++ W ++ C) :=
    clockwise_refine_middle_closed_arcs S.Ω (L.bump r).1.2.2.1 (L.bump s).1.2.2.1
      (L.bump s).1.2.2.2 (L.bump r).1.2.2.2 h hU hW
  have finish_outside (ho : S.Ω.IsClockwiseSeq ([L.left 0,L.left 1] ++ U ++ [L.right 0] ++ W ++ [L.right 1]))
      (hK₁ : Disjoint V(K) V(L.path 1)) : False := by
    apply hno
    rcases hcase with h | h
    · exact L.obstruction_of_mixed_middle_cross h hUn hWn ho hJb hKb hJK hJ₀ hK₀ hJ₁ hK₁
    · exact L.obstruction_of_mixed_middle_cross h hUn hWn ho rev hJb hJK.symm hK₀ hJ₀ hK₁ hJ₁
  fin_cases i
  · exact (by decide : ¬ (1 : Fin 6) < 0) hi |>.elim
  · exact (lt_irrefl _ hi).elim
  · have er : r = 1 := Fin.ext (by change r.val + 1 = 2 at hr; omega)
    have es : s = 3 := Fin.ext hs
    subst r s
    have h := refine_arcs (A := [L.left 0]) (B := [L.left 4,L.left 5,L.right 0,L.right 5,L.right 4])
      (C := []) (base.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
    have hrot : S.Ω.IsClockwiseSeq (([L.left 0] ++ U ++ [L.left 5]) ++ ([L.right 0,L.right 5] ++ W)) := by
      apply h.sublist
      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using
        ((((List.Sublist.refl [L.left 0]).append (List.Sublist.refl U)).append
          (show [L.left 5,L.right 0,L.right 5].Sublist [L.left 4,L.left 5,L.right 0,L.right 5,L.right 4] from by simp)).append
          (List.Sublist.refl W))
    have ho : S.Ω.IsClockwiseSeq ([L.flip.left 0,L.flip.left 1] ++ W ++ [L.flip.right 0] ++ U ++ [L.flip.right 1]) := by
      change S.Ω.IsClockwiseSeq ([L.right 0,L.right 5] ++ W ++ [L.left 0] ++ U ++ [L.left 5])
      simpa only [List.append_assoc] using hrot.append_comm
    have hK₅ := hKord 5 (by decide) (by decide) (by decide) (by decide)
    apply hno
    rcases hcase with h | h
    · exact L.flip.obstruction_of_mixed_middle_cross_of_upper_first h hWn hUn ho hJb hKb hJK hJ₀ hK₀ hJ₅ hK₅
    · exact L.flip.obstruction_of_mixed_middle_cross_of_upper_first h hWn hUn ho rev hJb hJK.symm hK₀ hJ₀ hK₅ hJ₅
  · have er : r = 2 := Fin.ext (by change r.val + 1 = 3 at hr; omega)
    have es : s = 4 := Fin.ext hs
    subst r s
    have h := refine_arcs (A := [L.left 0,L.left 1]) (B := [L.left 5,L.right 0,L.right 5])
      (C := [L.right 1]) (base.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
    exact finish_outside (h.sublist (by
      exact ((((List.Sublist.refl [L.left 0,L.left 1]).append (List.Sublist.refl U)).append
        (show [L.right 0].Sublist [L.left 5,L.right 0,L.right 5] from by simp)).append
        (List.Sublist.refl W)).append (List.Sublist.refl [L.right 1])))
      (hKord 1 (by decide) (by decide) (by decide) (by decide))
  · have er : r = 3 := Fin.ext (by change r.val + 1 = 4 at hr; omega)
    have es : s = 5 := Fin.ext hs
    subst r s
    have h := refine_arcs (A := [L.left 0,L.left 1,L.left 2]) (B := [L.right 0])
      (C := [L.right 2,L.right 1]) (base.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
    exact finish_outside (h.sublist (by
      exact (((((List.prefix_append [L.left 0,L.left 1] [L.left 2]).sublist.append (List.Sublist.refl U)).append
        (List.Sublist.refl [L.right 0])).append (List.Sublist.refl W)).append
        ((List.suffix_append [L.right 2] [L.right 1]).sublist))))
      (hKord 1 (by decide) (by decide) (by decide) (by decide))
  · exact (lt_irrefl _ hi₅).elim


/-- An outside tunnel may use a terminal stub on the next ordinary
bump. Its joining path still has access to the original exterior foot. -/
theorem Leap.no_outer_tunnel_with_adjacent_stub_after_deletion (L : Leap S 5)
    (hno : ¬ HasSocietyObstruction S)
    (hone : ∀ M : Leap S 4, ∀ x y, M.ExposedAt x → M.ExposedAt y → x = y)
    {v : V} (hv : v ∈ V(L.path 0)) (hchoice : L.ExposedAt v ∨ L.OuterContactAt v)
    (hj : L.NoJumpAfterDeleting v)
    {X Y Z Q₀ Q₁ Q₂ : Graph V E} {p q a b x y : V}
    (hp : IsGraphPathWithEnds (L.path 1) X (L.left 1) p)
    (hm : IsGraphPathWithEnds (L.path 1) Y p q)
    (hq : IsGraphPathWithEnds (L.path 1) Z q (L.right 1))
    (hXY : V(X) ∩ V(Y) = {p}) (hYZ : V(Y) ∩ V(Z) = {q}) (hXZ : Disjoint V(X) V(Z))
    (hQ₀ : IsGraphPathWithEnds (S.deleteBarVertex v).G Q₀ p q)
    (hQ₁ : IsGraphPathWithEnds (S.deleteBarVertex v).G Q₁ a x)
    (hQ₂ : IsGraphPathWithEnds (S.deleteBarVertex v).G Q₂ y b)
    (hQ₀f : Disjoint (V(Q₀) \ {p,q}) L.ordinaryFrame)
    (hQ₁f : V(Q₁) ∩ V(L.path 1) ⊆ {x})
    (hQ₂f : V(Q₂) ∩ V(L.path 1) ⊆ {y})
    (hQ₁d : Disjoint V(Q₁) V(Q₀)) (hQ₂d : Disjoint V(Q₂) V(Q₀))
    (hx : x ∈ V(Y) \ {p,q}) (hy : y ∈ V(Y) \ {p,q})
    (hQ₁bar : V(Q₁) ∩ S.Ω.bar ⊆ {a}) (hQ₂bar : V(Q₂) ∩ S.Ω.bar ⊆ {b})
    (hQ₁ord : ∀ j, j ≠ 0 → j ≠ 1 → Disjoint V(Q₁) V(L.path j))
    (hQ₂ord : ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → Disjoint V(Q₂) V(L.path j))
    (hQ₂co : IsCoterminalOn (L.path 2) Q₂ (L.left 2) (L.right 2) y b)
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hb : (b ∈ S.Ω.interval (L.left 1) (L.left 2) ∨ b = L.left 2) ∨
      (b = L.right 2 ∨ b ∈ S.Ω.interval (L.right 2) (L.right 1))) : False := by
  have hOrd := L.ordinary_nested_feet (show (1 : Fin 6) ≠ 0 by decide) (show (1 : Fin 6) < 2 by decide)
  have hbl : L.left 2 ∈ S.Ω.interval (L.left 1) (L.right 1) :=
    S.Ω.mem_interval_of_lt hOrd (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
  have hbr : L.right 2 ∈ S.Ω.interval (L.left 1) (L.right 1) :=
    S.Ω.mem_interval_of_lt hOrd (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
  have hbI : b ∈ S.Ω.interval (L.left 1) (L.right 1) := by
    rcases hb with (h | rfl) | (rfl | h)
    · exact S.Ω.interval_subset_interval_left hbl h
    · exact hbl
    · exact hbr
    · exact S.Ω.interval_subset_interval_right hbr h
  have hab : a ≠ b := fun e => disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) ha (e.symm ▸ hbI)
  obtain ⟨J,K,hJb,hKb,hJK,hvJ,hvK,hJord,hKV⟩ :=
    L.tunnel_reduced_bumps_and_support_after_deletion (by decide : (1 : Fin 6) ≠ 0) hv
      hp hm hq hXY hYZ hXZ hQ₀ hQ₁ hQ₂ hQ₀f hQ₁f hQ₂f hQ₁d hQ₂d hx hy hQ₁bar hQ₂bar ha.1.1 hbI.1.1 hab
  obtain ⟨M,hM₀,_,_,hM,hMN,hMC⟩ := L.restrict_outer_preserves_chosen_deletion hv hchoice hj
  have hMl : M.left 1 = L.left 2 := (hM 1 (by decide)).2.1
  have hMr : M.right 1 = L.right 2 := (hM 1 (by decide)).2.2
  have hP₂ : M.path 1 = L.path 2 := (hM 1 (by decide)).1
  have hJM (i : Fin 5) (hi : i ≠ 0) : Disjoint V(J) V(M.path i) := by
    rw [(hM i hi).1]
    exact hJord i.succ (Fin.succ_ne_zero _) (fun e => hi (Fin.succ_injective _ e))
  have hKM (i : Fin 5) (hi : i ≠ 0) (hi₁ : i ≠ 1) : Disjoint V(K) V(M.path i) := by
    have h₁ : i.succ ≠ 1 := fun e => hi (Fin.succ_injective _ e)
    have h₂ : i.succ ≠ 2 := fun e => hi₁ (Fin.succ_injective _ e)
    have h₀ := Fin.succ_ne_zero i
    rw [(hM i hi).1]
    exact (((hQ₁ord _ h₀ h₁).union_left ((L.disjoint h₁.symm).mono_left hm.le.vertexSet_mono)).union_left
      (hQ₂ord _ h₀ h₁ h₂)).mono_left hKV
  have hKa : M.HasOuterAccess K v a := by
    intro t ht ht₂
    have ht₂' : t ∉ V(L.path 2) := hP₂ ▸ ht₂
    have hY₂ := (L.disjoint (show (1 : Fin 6) ≠ 2 by decide)).mono_left hm.le.vertexSet_mono
    have hvY : v ∉ V(Y) := fun h =>
      disjoint_left.mp (L.disjoint (show (0 : Fin 6) ≠ 1 by decide)) hv (hm.le.vertexSet_mono h)
    have hvQ₁ : v ∉ V(Q₁) := fun h => (hQ₁.le.vertexSet_mono h).2 rfl
    have hvQ₂ : v ∉ V(Q₂) := fun h => (hQ₂.le.vertexSet_mono h).2 rfl
    have hle := deleteVertices_le S.G ({v} : Set V)
    have hQ₁' := hQ₁.mono hle
    have hQ₂' := hQ₂.mono hle
    have hQ₁₂ := hQ₁ord 2 (by decide) (by decide)
    suffices ∃ R, v ∉ V(R) ∧ IsGraphPathWithEnds S.G R t a ∧ Disjoint V(R) V(L.path 2) by
      simpa only [hP₂] using this
    rcases hKV ht with (h | h) | h
    · obtain ⟨R,hRle,_,hR⟩ := hQ₁'.exists_subpath h hQ₁'.left_mem
      exact ⟨R,fun h => hvQ₁ (hRle.vertexSet_mono h),hR,hQ₁₂.mono_left hRle.vertexSet_mono⟩
    · obtain ⟨R,hRle,_,hR⟩ := hm.exists_subpath h hx.1
      obtain ⟨F,hF,hFV⟩ := Society.exists_path_subset_union_of_paths
        (hR.mono (L.bump 1).1.1.le) hQ₁'.symm
      exact ⟨F,fun h => (hFV h).elim (fun h => hvY (hRle.vertexSet_mono h)) hvQ₁,hF,
        ((hY₂.mono_left hRle.vertexSet_mono).union_left hQ₁₂).mono_left hFV⟩
    · obtain ⟨N,hNle,_,hN⟩ := hm.exists_subpath hy.1 hx.1
      exact tunnel_path_to_far_foot (hN.mono (L.bump 1).1.1.le) hQ₂'.symm hQ₁'.symm
        (coterminal_swap hQ₂co) (hY₂.mono_left hNle.vertexSet_mono) hQ₁₂ ht₂'
        (fun h => hvY (hNle.vertexSet_mono h)) hvQ₂ hvQ₁ (Or.inl h)
  have finish {P Q : Graph V E} {a b c d : V}
      (hP : IsBump S P a c) (hQ : IsBump S Q b d) (hPQ : Disjoint V(P) V(Q))
      (hvPQ : v ∉ V(P) ∪ V(Q))
      (hPo : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(P) V(M.path i))
      (hQo : ∀ i, i ≠ 0 → i ≠ 1 → Disjoint V(Q) V(M.path i))
      (hPa : M.HasOuterAccess P v c) (hQa : M.HasOuterAccess Q v b)
      (hOrd : [a,b,c,d].Sublist ([M.right 1] ++
        S.Ω.intervalList (M.bump 1).1.2.2.2 (M.bump 1).1.2.2.1 ++ [M.left 1])) : False := by
    obtain ⟨hb,hc⟩ := middle_feet_of_closed_interval_sublist S.Ω
      (M.bump 1).1.2.2.2 (M.bump 1).1.2.2.1 (M.bump 1).1.2.1.symm hOrd
    rcases eq_or_ne v (M.left 0) with rfl | hv₀
    · have hT : IsGraphPathWithEnds (M.path 0) (M.path 0) (M.right 0) (M.left 0) :=
        (M.bump 0).1.1.symm.of_le le_rfl
      obtain ⟨hTP,hTQ⟩ := M.inside_tail_disjoint_of_outer_cross_of_access (by decide) hMN hT hc hb hPa hQa
      exact hno (M.obstruction_of_disjoint_exterior_cross (by decide) hP hQ hPQ
        hTP.symm hTQ.symm hPo hQo hOrd)
    rcases hMC with hExp | hCo
    · exact M.no_outer_cross_after_deleting_exposure_of_access (by decide) hno hExp hv₀ hMN
        hP hQ hPQ hvPQ hPo hQo hPa hQa hb hc (fun h =>
          (clockwise_refine_interval S.Ω (M.bump 1).1.2.2.2 (M.bump 1).1.2.2.1 h).sublist
            (hOrd.append (List.Sublist.refl _)))
    · exact M.no_outer_cross_after_deleting_outer_contact_of_access (by decide) hno hone
        (hM₀.symm ▸ hv) hv₀ hCo hMN hP hQ hPQ hPo hQo hPa hQa hOrd
  have hbase : S.Ω.IsClockwiseSeq ([L.right 2] ++ [L.right 1,L.left 1] ++ [L.left 2]) := by
    change S.Ω.IsClockwiseSeq ([L.left 1,L.left 2] ++ [L.right 2,L.right 1]) at hOrd
    exact hOrd.append_comm
  have haord : S.Ω.IsClockwiseSeq [L.right 2,L.right 1,a,L.left 1,L.left 2] :=
    clockwise_insert_between S.Ω (L := [L.right 2]) (M := [L.left 2]) hbase ha
  let I := S.Ω.intervalList (M.bump 1).1.2.2.2 (M.bump 1).1.2.2.1
  have open_sub {Z : List V} (h : S.Ω.IsClockwiseSeq (L.right 2 :: (Z ++ [L.left 2]))) :
      Z.Sublist I :=
    sublist_intervalList_of_clockwise _ _ (M.bump 1).1.2.1.symm (by simpa only [hMl,hMr] using h)
  have inside_wide {Z : List V} (h : Z.Sublist I) : Z.Sublist ([M.right 1] ++ I ++ [M.left 1]) :=
    h.trans ((List.suffix_append [M.right 1] I).sublist.trans (List.prefix_append _ [M.left 1]).sublist)
  have hbaseSub : [L.right 1,a,L.left 1].Sublist I := open_sub haord
  have hvo : v ∉ V(J) ∪ V(K) := fun h => h.elim hvJ hvK
  have hJco {a b : V} : IsCoterminalOn (M.path 1) J (M.left 1) (M.right 1) a b :=
    Or.inl (hJM 1 (by decide))
  have left_finish (ho : [L.right 1,a,L.left 1,b].Sublist ([M.right 1] ++ I ++ [M.left 1])) : False := by
    have hc := (middle_feet_of_closed_interval_sublist S.Ω (M.bump 1).1.2.2.2 (M.bump 1).1.2.2.1
      (M.bump 1).1.2.1.symm ho).2
    exact finish hJb hKb hJK hvo (fun i hi _ => hJM i hi) hKM
      (M.outer_access_of_coterminal hJb.1.1.symm hvJ hc hJco) hKa ho
  have right_finish (ho : [b,L.right 1,a,L.left 1].Sublist ([M.right 1] ++ I ++ [M.left 1])) : False := by
    have hd := (middle_feet_of_closed_interval_sublist S.Ω (M.bump 1).1.2.2.2 (M.bump 1).1.2.2.1
      (M.bump 1).1.2.1.symm ho).1
    have hKrev : IsBump S K b a := ⟨Society.IsOmegaPathWithEnds.symm S hKb.1,hKb.2.trans (pair_comm _ _).subset⟩
    exact finish hKrev hJb hJK.symm (union_comm _ _ ▸ hvo) hKM (fun i hi _ => hJM i hi)
      hKa (M.outer_access_of_coterminal hJb.1.1 hvJ hd hJco) ho
  rcases hb with (hb | rfl) | (rfl | hb)
  · have h := clockwise_insert_between S.Ω (L := [L.right 2,L.right 1,a]) (M := []) haord hb
    exact left_finish (inside_wide (open_sub h))
  · apply left_finish
    rw [← hMl]
    exact (hbaseSub.append (List.Sublist.refl [M.left 1])).trans
      (List.suffix_append [M.right 1] (I ++ [M.left 1])).sublist
  · apply right_finish
    rw [← hMr]
    exact ((List.Sublist.refl [M.right 1]).append hbaseSub).trans (List.prefix_append _ [M.left 1]).sublist
  · have h := clockwise_insert_between S.Ω (L := []) (M := [a,L.left 1,L.left 2]) haord hb
    exact right_finish (inside_wide (open_sub h))

end Paper2.ExtKNTW18Leaps
