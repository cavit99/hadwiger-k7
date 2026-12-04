module

public import Paper2.ExtKNTW18Nest.AnnularRingClosure
import Paper2.ExtKNTW18Nest.AnnularRootSlots
import Paper2.ExtKNTW18Nest.AnnularBridge
import Paper2.ExtKNTW18Nest.PinchedAnnulus
import Paper2.ExtKNTW18Nest.RotateArcs
import Paper2.ExtKNTW18Nest.WeightedEar

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E X F : Type} {S U : Society V E} {N : Neighborhood V E}

/-- Both directions of a rotated old bank preserve the old arc loads
up to relabelling the gaps. -/
theorem WeightedCut.arcs_for_annular_bank {P : Presentation N} {s d : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (W : WeightedCut S U P C R d) (t : Fin (W.n + 1) → V)
    (ht : (∃ k : Fin (W.n + 1), ∀ i, t i = W.t (i + k)) ∨
      (∃ k : Fin (W.n + 1), ∀ i, t i = W.t (k - i))) :
    ∃ a : BoundaryArcs V W.n, a.CoversEdges (coreInDisc S U P W.disc) ∧
      (∀ i, i ∈ a.slots (t i)) ∧
      ∀ i, ∃ j, a.traversers V(coreInDisc S U P W.disc) i =
        W.arcs.traversers V(coreInDisc S U P W.disc) j := by
  rcases ht with ⟨k, hrot⟩ | ⟨k, hrev⟩
  · obtain ⟨a, ha, hg⟩ := rotate_arc_assignment W.arcs k
    refine ⟨a, ?_, fun i => (ha _ _).2 (hrot i ▸ W.root (i + k)), fun i => ⟨i + k, hg _ i⟩⟩
    intro e he
    obtain ⟨i, hi⟩ := W.covers e he
    exact ⟨i - k, fun v hv => (ha _ _).2 (by simpa only [sub_add_cancel] using hi v hv)⟩
  · obtain ⟨a, ha, har, hg⟩ := W.exists_reversed_arcs k t hrev
    exact ⟨a, ha, har, fun i => ⟨k - i - 1, hg i⟩⟩

/-- Assign slots to the stripped opened shell. Its bridges are taken
relative to the edgeless graph on the boundary feet. Consecutive
outer feet already have a common slot for each restored ring edge. -/
theorem schedule_opened_annular_shell {T : Society X F} (hT : T.IsRuralSociety)
    {p q : ℕ} (s : Fin (p + 1) → X) (r : Fin (q + 1) → X)
    (hs : Function.Injective s) (hr : Function.Injective r)
    (hbar : T.Ω.bar = range s ∪ range r) (hsep : Disjoint (range s) (range r))
    (hcross₁ : ∀ {i j x y}, i < j → y < x →
      Disjoint ({r i, s x} : Set X) {r j, s y} → T.Ω.Crosses (r i) (s x) (r j) (s y))
    (hcross₂ : ∀ {i x y z}, x < y → y < z →
      Disjoint ({s x, s z} : Set X) {r i, s y} → T.Ω.Crosses (s x) (s z) (r i) (s y))
    (hone : ∀ J, GM14.IsBridge T.G (Graph.noEdge T.Ω.bar F) J →
      (V(J) ∩ range r).Subsingleton) :
    ∃ (b : Fin (q + 1) → Fin (p + 1)) (a : BoundaryArcs X q),
      Monotone b ∧ b (Fin.last q) = Fin.last p ∧ a.CoversEdges T.G ∧
      (∀ i, i ∈ a.slots (r i)) ∧
      (∀ j i, j ≤ b i → (∀ k < i, b k ≤ j) → i ∈ a.slots (s j)) ∧
      (∀ i, (a.traversers V(T.G) i).ncard ≤ 2) ∧
      a.traversers V(T.G) (Fin.last q) = ∅ ∧
      ∀ j k, j.val + 1 = k.val → (a.slots (r j) ∩ a.slots (r k)).Nonempty := by
  have hH : Graph.noEdge T.Ω.bar F ≤ T.G :=
    noEdge_le_iff.mpr T.bar_subset
  have hV : V(Graph.noEdge T.Ω.bar F) = T.Ω.bar := rfl
  obtain ⟨b, home, hb, hLast, hedge⟩ :=
    ordered_blocks_of_open_annulus hT s r hs hr hbar hsep hcross₁ hcross₂ hH hV
      (fun _ he => (by simp at he : False).elim) hone
  have hsG : range s ⊆ V(T.G) := fun _ h => T.bar_subset (hbar ▸ Or.inl h)
  have hrG : range r ⊆ V(T.G) := fun _ h => T.bar_subset (hbar ▸ Or.inr h)
  obtain ⟨a, ha, har, has, hl, hz, hpair⟩ := band_schedule_with_consecutive_roots
    s r hs hr hsG hrG b hb hLast (fun j i h =>
      (Set.disjoint_left.mp hsep (mem_range_self j) (h.symm ▸ mem_range_self i)).elim) home hedge
  refine ⟨b, a, hb, hLast, ha, har, has, fun i => ?_, hz, hpair⟩
  exact (ncard_le_ncard (hl i) ((finite_singleton _).insert _)).trans
    (by simpa only [ncard_singleton] using ncard_insert_le (s (b i)) ({r i} : Set X))

/-- For a slit between inner feet, the labels identify the opened
vertices bijectively with the original shell vertices. -/
theorem splice_projected_annular_band {G A B : Graph V E} {H : Graph X F}
    {p q : ℕ} (hq : 0 < q) (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (K : AnnularRingClosure G A B r) (hA : A ≤ G) (hG : V(G).Finite)
    (hcommon : V(A) ∩ V(B) ⊆ range s)
    (ss : Fin (p + 1) → X) (rr : Fin (q + 1) → X)
    (π : X → V) (hπ : InjOn π V(H)) (hV : π '' V(H) = V(B))
    (hsH : range ss ⊆ V(H)) (hrH : range rr ⊆ V(H))
    (hs : ∀ j, π (ss j) = s j) (hr : ∀ j, π (rr j) = r j)
    (hlift : ∀ e ∈ E(B), ∃ f x y, H.IsLink f x y ∧ B.IsLink e (π x) (π y))
    (a : BoundaryArcs V p) (ha : a.CoversEdges A) (har : ∀ j, j ∈ a.slots (s j))
    (b : Fin (q + 1) → Fin (p + 1)) (hb : Monotone b) (hbLast : b (Fin.last q) = Fin.last p)
    (d : BoundaryArcs X q) (hd : d.CoversEdges H)
    (hdr : ∀ j, j ∈ d.slots (rr j))
    (hds : ∀ j i, j ≤ b i → (∀ k < i, b k ≤ j) → i ∈ d.slots (ss j))
    (hload : ∀ i, (d.traversers V(H) i).ncard ≤ 2)
    (hzero : d.traversers V(H) (Fin.last q) = ∅)
    (hpair : ∀ j k, j.val + 1 = k.val → (d.slots (rr j) ∩ d.slots (rr k)).Nonempty) :
    ∃ c : BoundaryArcs V q, c.CoversEdges G ∧ (∀ i, i ∈ c.slots (r i)) ∧
      ∀ i, ∃ j, (c.traversers V(G) i).ncard ≤ (a.traversers V(A) j).ncard + 2 := by
  obtain ⟨u, hu, hug⟩ := relabel_annular_arcs d π hπ
  have hroof (j : Fin (q + 1)) : r j ∈ V(K.openBand) := by
    rw [K.open_vertices, ← hV, ← hr j]
    exact mem_image_of_mem π (hrH (mem_range_self j))
  have hcover : u.CoversEdges K.openBand := by
    intro e he
    obtain ⟨i, hi⟩ := K.extend_projected_cover d π rr hrH hr hpair
      (projected_shell_cover d hd π hlift) e he
    refine ⟨i, fun v hv => ?_⟩
    obtain ⟨x, hx, rfl, hxi⟩ := hi v hv
    rw [hu x hx]
    exact hxi
  have hug' (i : Fin (q + 1)) : u.traversers V(K.openBand) i = π '' d.traversers V(H) i := by
    rw [K.open_vertices, ← hV, hug]
  obtain ⟨c, hc, hcr, hcg, _⟩ := splice_scheduled_annular_band hq hA K.closed_le_core K.open_le_closed
    K.core_union (K.open_vertices.trans K.closed_vertices.symm) hG s r
    (fun _ ⟨j, hj⟩ => hj ▸ hroof j) (K.closed_vertices.symm ▸ hcommon) K.wrap_inc
    a ha har b hb hbLast u hcover
    (fun j => by rw [← hr j, hu _ (hrH (mem_range_self j))]; exact hdr j)
    (fun j i hj hk => by rw [← hs j, hu _ (hsH (mem_range_self j))]; exact hds j i hj hk)
    (fun i => by rw [hug', (hπ.mono fun _ h => h.1).ncard_image]; exact hload i)
    (by rw [hug', hzero, image_empty])
  exact ⟨c, hc, hcr, fun i => ⟨b i, hcg i⟩⟩

/-- At a slit through an old foot, keep the last lifted occurrence
separate until the scheduled band is ready to close. -/
theorem splice_projected_annular_band_at_split_foot {G A B : Graph V E} {H : Graph X F}
    {p q : ℕ} (hq : 0 < q) (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (K : AnnularRingClosure G A B r) (hA : A ≤ G) (hG : V(G).Finite) (hH : V(H).Finite)
    (hcommon : V(A) ∩ V(B) ⊆ range s)
    (ss : Fin (p + 2) → X) (rr : Fin (q + 1) → X) (hs : Function.Injective ss)
    (hsep : Disjoint (range ss) (range rr))
    (π : X → V) (hπ : InjOn π (V(H) \ {ss (Fin.last (p + 1))})) (hV : π '' V(H) = V(B))
    (hsH : range ss ⊆ V(H)) (hrH : range rr ⊆ V(H))
    (hπs : ∀ j : Fin (p + 1), π (ss j.castSucc) = s j)
    (hlast : π (ss (Fin.last (p + 1))) = s 0) (hπr : ∀ j, π (rr j) = r j)
    (hlift : ∀ e ∈ E(B), ∃ f x y, H.IsLink f x y ∧ B.IsLink e (π x) (π y))
    (a : BoundaryArcs V p) (ha : a.CoversEdges A) (har : ∀ j, j ∈ a.slots (s j))
    (b : Fin (q + 1) → Fin (p + 2)) (hb : Monotone b) (hbLast : b (Fin.last q) = Fin.last (p + 1))
    (d : BoundaryArcs X q) (hd : d.CoversEdges H)
    (hdr : ∀ j, j ∈ d.slots (rr j))
    (hds : ∀ j i, j ≤ b i → (∀ k < i, b k ≤ j) → i ∈ d.slots (ss j))
    (hload : ∀ i, (d.traversers V(H) i).ncard ≤ 2)
    (hzero : d.traversers V(H) (Fin.last q) = ∅)
    (hpair : ∀ j k, j.val + 1 = k.val → (d.slots (rr j) ∩ d.slots (rr k)).Nonempty) :
    ∃ c : BoundaryArcs V q, c.CoversEdges G ∧ (∀ i, i ∈ c.slots (r i)) ∧
      ∀ i, ∃ j, (c.traversers V(G) i).ncard ≤ (a.traversers V(A) j).ncard + 2 := by
  classical
  let z := ss (Fin.last (p + 1))
  let label (x : X) : Option V := if x = z then none else some (π x)
  have hlabel (x : X) : (label x).getD (s 0) = π x := by
    by_cases hx : x = z
    · change (if x = z then (none : Option V) else some (π x)).getD (s 0) = π x
      rw [ite_eq_left hx, Option.getD_none, hx]
      exact hlast.symm
    · simp [label, hx]
  have hlabelInj : InjOn label V(H) := by
    intro x hx y hy hxy
    by_cases hz : x = z
    · have hyz : y = z := by simpa [label, hz] using hxy.symm
      exact hz.trans hyz.symm
    · have hyz : y ≠ z := by
        intro hyz
        simp [label, hz, hyz] at hxy
      exact hπ ⟨hx, hz⟩ ⟨hy, hyz⟩ (by simpa [label, hz, hyz] using hxy)
  have hports (j : Fin (p + 1)) : label (ss j.castSucc) = some (s j) := by
    have hne : ss j.castSucc ≠ z := hs.ne (Fin.castSucc_ne_last j)
    simp [label, hne, hπs]
  have hroot (j : Fin (q + 1)) : label (rr j) = some (r j) := by
    have hne : rr j ≠ z := fun h => Set.disjoint_left.mp hsep
      (mem_range_self (Fin.last (p + 1))) ⟨j, h⟩
    simp [label, hne, hπr]
  obtain ⟨u, hu, hug⟩ := relabel_annular_arcs d label hlabelInj
  have part (x : X) (hx : x ∈ V(H)) (i : Fin (q + 1)) (hi : i ∈ d.slots x) :
      i ∈ u.slots (label x) := by rw [hu _ hx]; exact hi
  have hXs (v : V) (hv : v ∈ V(K.openBand)) : some v ∈ label '' V(H) := by
    obtain ⟨x, hx, rfl⟩ := (K.open_vertices.trans hV.symm) ▸ hv
    by_cases hxz : x = z
    · refine ⟨ss (0 : Fin (p + 1)).castSucc, hsH (mem_range_self _), ?_⟩
      rw [hports, hxz, hlast]
    · exact ⟨x, hx, by simp [label, hxz]⟩
  have hzeroLabel : label z = none := by simp [label]
  have hzH : z ∈ V(H) := hsH (mem_range_self _)
  have hcover := K.extend_projected_cover d π rr hrH hπr hpair (projected_shell_cover d hd π hlift)
  refine splice_annular_band_at_split_foot hq hA K.closed_le_core K.open_le_closed
    K.core_union (K.open_vertices.trans K.closed_vertices.symm) hG s r ?_ ?_
    (K.closed_vertices.symm ▸ hcommon) K.wrap_inc a ha har b hb hbLast u (hH.image label)
    hXs ⟨z, hzH, hzeroLabel⟩ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [K.open_vertices, ← hV, ← hπs 0]
    exact mem_image_of_mem _ (hsH (mem_range_self _))
  · rintro v ⟨j, rfl⟩
    rw [K.open_vertices, ← hV, ← hπr j]
    exact mem_image_of_mem _ (hrH (mem_range_self _))
  · intro e he
    obtain ⟨i, hi⟩ := hcover e he
    refine ⟨i, fun v hv => ?_⟩
    obtain ⟨x, hxH, heq, hx⟩ := hi v hv
    exact ⟨label x, (hlabel x).trans heq, part x hxH i hx⟩
  · intro j
    rw [← hroot j]
    exact part _ (hrH (mem_range_self _)) _ (hdr j)
  · intro j i hj hk
    rw [← hports j]
    exact part _ (hsH (mem_range_self _)) _ (hds _ _ hj hk)
  · rw [← hzeroLabel]
    exact part _ hzH _ (hds _ _ (hbLast ▸ le_rfl) (fun _ _ => Fin.le_last _))
  · intro i
    rw [hug, (hlabelInj.mono fun _ h => h.1).ncard_image]
    exact hload i
  · rw [hug, hzero, image_empty]

/-- Read a pinched shell schedule on its three labelled copies of the
contact. The slit edge witnesses a common slot for the first two. -/
theorem splice_projected_pinched_annular_band {G A B : Graph V E} {H : Graph X F}
    {p q : ℕ} (hq : 0 < q) (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (K : AnnularRingClosure G A B r) (hA : A ≤ G) (hG : V(G).Finite) (hH : V(H).Finite)
    (hcommon : V(A) ∩ V(B) ⊆ range s)
    (ss : Fin (p + 2) → X) (rr : Fin (q + 1) → X) (hs : Function.Injective ss)
    (hsep : Disjoint (range ss) (range rr))
    (π : X → V) (hπ : InjOn π (V(H) \ {ss 0, ss (Fin.last (p + 1))}))
    (hV : π '' (V(H) \ {ss 0, ss (Fin.last (p + 1))}) = V(B))
    (hsH : range ss ⊆ V(H)) (hrH : range rr ⊆ V(H))
    (hπs : ∀ j : Fin (p + 1), π (ss j.castSucc) = s j)
    (hlast : π (ss (Fin.last (p + 1))) = s 0) (hπr : ∀ j, π (rr j) = r j)
    (hshared : r 0 = s 0)
    (hslit : ∃ e, H.IsLink e (ss 0) (rr 0))
    (hlift : ∀ e ∈ E(B), ∃ f x y, H.IsLink f x y ∧ B.IsLink e (π x) (π y))
    (a : BoundaryArcs V p) (ha : a.CoversEdges A) (har : ∀ j, j ∈ a.slots (s j))
    (b : Fin (q + 1) → Fin (p + 2)) (hb : Monotone b) (hbLast : b (Fin.last q) = Fin.last (p + 1))
    (d : BoundaryArcs X q) (hd : d.CoversEdges H)
    (hdr : ∀ j, j ∈ d.slots (rr j))
    (hds : ∀ j i, j ≤ b i → (∀ k < i, b k ≤ j) → i ∈ d.slots (ss j))
    (hload : ∀ i, (d.traversers V(H) i).ncard ≤ 2)
    (hzero : d.traversers V(H) (Fin.last q) = ∅)
    (hpair : ∀ j k, j.val + 1 = k.val → (d.slots (rr j) ∩ d.slots (rr k)).Nonempty) :
    ∃ c : BoundaryArcs V q, c.CoversEdges G ∧ (∀ i, i ∈ c.slots (r i)) ∧
      ∀ i, ∃ j, (c.traversers V(G) i).ncard ≤ (a.traversers V(A) j).ncard + 2 := by
  classical
  let y := ss 0
  let z := ss (Fin.last (p + 1))
  let label (x : X) : Option (Option V) :=
    if x = y then some none else if x = z then none else some (some (π x))
  have hyz : y ≠ z := hs.ne (by
    intro h
    have he := congrArg Fin.val h
    simp at he)
  have hyπ : π y = s 0 := hπs 0
  have hlay (x : X) : (mergeFirstOldFoot (s 0) (label x)).getD (s 0) = π x := by
    by_cases hx : x = y
    · simp [label, hx, mergeFirstOldFoot, hyπ]
    · by_cases hxz : x = z
      · have hzL : label z = none := by simp [label, hyz.symm]
        rw [hxz, hzL]
        exact hlast.symm
      · simp [label, hx, hxz, mergeFirstOldFoot]
  have hlabelInj : InjOn label V(H) := by
    intro x hx x' hx' hxx'
    by_cases hxy : x = y
    · have hxy' : x' = y := by
        by_contra h
        by_cases hz' : x' = z
        · have hzy : z = y := by simpa [label, hxy, hz'] using hxx'.symm
          exact hyz hzy.symm
        · simp [label, hxy, h, hz'] at hxx'
      exact hxy.trans hxy'.symm
    · have hxy' : x' ≠ y := by
        intro h
        by_cases hz' : x = z
        · have hzy : z = y := by simpa [label, h, hz'] using hxx'
          exact hyz hzy.symm
        · simp [label, hxy, h, hz'] at hxx'
      by_cases hxz : x = z
      · have hz' : x' = z := by simpa [label, hxy, hxy', hxz, hyz.symm] using hxx'.symm
        exact hxz.trans hz'.symm
      · have hxz' : x' ≠ z := by
          intro h
          simp [label, hxy, hxz, h, hyz.symm] at hxx'
        exact hπ ⟨hx, fun h => h.elim hxy hxz⟩ ⟨hx', fun h => h.elim hxy' hxz'⟩
          (by simpa [label, hxy, hxy', hxz, hxz'] using hxx')
  have hports (j : Fin (p + 1)) : label (ss j.castSucc) = pinchedOldFoot s j := by
    by_cases hj : j = 0
    · subst j
      simp [label, y, pinchedOldFoot]
    · have hne₁ : ss j.castSucc ≠ y := hs.ne (fun h => hj (by simpa using congrArg Fin.val h))
      have hne₂ : ss j.castSucc ≠ z := hs.ne (Fin.castSucc_ne_last j)
      simp [label, pinchedOldFoot, hj, hne₁, hne₂, hπs]
  have hrdis (j : Fin (q + 1)) (k : Fin (p + 2)) : rr j ≠ ss k := fun h =>
    Set.disjoint_left.mp hsep (mem_range_self k) ⟨j, h⟩
  have hroot (j : Fin (q + 1)) : label (rr j) = some (some (r j)) := by
    simp [label, y, z, hrdis, hπr]
  obtain ⟨u, hu, hug⟩ := relabel_annular_arcs d label hlabelInj
  have part (x : X) (hx : x ∈ V(H)) (i : Fin (q + 1)) (hi : i ∈ d.slots x) :
      i ∈ u.slots (label x) := by rw [hu _ hx]; exact hi
  have hXs (v : V) (hv : v ∈ V(K.openBand)) : some (some v) ∈ label '' V(H) := by
    obtain ⟨x, hx, rfl⟩ := (K.open_vertices.trans hV.symm) ▸ hv
    have hxy : x ≠ y := fun h => hx.2 (Or.inl h)
    have hxz : x ≠ z := fun h => hx.2 (Or.inr h)
    exact ⟨x, hx.1, by simp [label, hxy, hxz]⟩
  have hyLabel : label y = some none := by simp [label]
  have hzLabel : label z = none := by simp [label, hyz.symm]
  have hyH : y ∈ V(H) := hsH (mem_range_self _)
  have hzH : z ∈ V(H) := hsH (mem_range_self _)
  have hmeet : (u.slots (some none) ∩ u.slots (some (some (s 0)))).Nonempty := by
    obtain ⟨e, he⟩ := hslit
    obtain ⟨i, hi⟩ := hd e he.edge_mem
    refine ⟨i, ?_, ?_⟩
    · exact hyLabel ▸ part y hyH _ (hi _ he.inc_left)
    · exact (hroot 0 |>.trans (congrArg (fun x => some (some x)) hshared)) ▸
        part (rr 0) (hrH (mem_range_self _)) _ (hi _ he.inc_right)
  have hrrV (j : Fin (q + 1)) : r j ∈ V(K.openBand) := by
    rw [K.open_vertices, ← hV, ← hπr j]
    exact mem_image_of_mem _ ⟨hrH (mem_range_self _), by simp [hrdis]⟩
  have hcover := K.extend_projected_cover d π rr hrH hπr hpair (projected_shell_cover d hd π hlift)
  refine splice_annular_band_at_pinched_foot hq hA K.closed_le_core K.open_le_closed
    K.core_union (K.open_vertices.trans K.closed_vertices.symm) hG s r
    (hshared ▸ hrrV 0) (fun _ ⟨j, hj⟩ => hj ▸ hrrV j) (K.closed_vertices.symm ▸ hcommon)
    K.wrap_inc a ha har b hb hbLast u (hH.image label)
    hXs ⟨y, hyH, hyLabel⟩ ⟨z, hzH, hzLabel⟩ hmeet ?_ ?_ ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨i, hi⟩ := hcover e he
    refine ⟨i, fun v hv => ?_⟩
    obtain ⟨x, hxH, heq, hx⟩ := hi v hv
    exact ⟨label x, (hlay x).trans heq, part x hxH i hx⟩
  · intro j
    rw [← hroot j]
    exact part _ (hrH (mem_range_self _)) _ (hdr j)
  · intro j i hj hk
    rw [← hports j]
    exact part _ (hsH (mem_range_self _)) _ (hds _ _ hj hk)
  · rw [← hzLabel]
    exact part _ hzH _ (hds _ _ (hbLast ▸ le_rfl) (fun _ _ => Fin.le_last _))
  · intro i
    rw [hug, (hlabelInj.mono fun _ h => h.1).ncard_image]
    exact hload i
  · rw [hug, hzero, image_empty]

end Paper2.ExtKNTW18Nest
