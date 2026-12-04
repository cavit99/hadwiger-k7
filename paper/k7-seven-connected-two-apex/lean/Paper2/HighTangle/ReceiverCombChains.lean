module

public import Paper2.HighTangle.ReceiverCombing
public import Paper2.HighTangle.CycleSplice

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

private theorem walk_copy_subgraph {V : Type} {G : SimpleGraph V} {a b x y : V}
    (P : G.Walk a b) (hx : a = x) (hy : b = y) : (P.copy hx hy).toSubgraph = P.toSubgraph := by
  cases hx
  cases hy
  rfl

/-- Comb an actual family of chains that meet only at junctions. The
chains missing the compass are fixed. Each remaining chain has its first
and last edges outside the padded compass, so those edges can be saved
and restored after combing the disjoint interior segments. -/
theorem receiver_comb_chain_family (gst : GST2022_middleFive) (k : ℕ) :
    ∃ p₀ q₀ : ℕ, ∃ hp₀ : 5 ≤ p₀, 3 ≤ q₀ ∧
      ∀ {I V : Type} [Finite I] [Finite V] {G : SimpleGraph V} {p q : ℕ}
        (hp : p₀ ≤ p) (_hq : q₀ ≤ q) (A : RailedAnnulus G p q)
        (a b : I → V) (P : ∀ i, G.Walk (a i) (b i)), Nat.card I ≤ k →
        (∀ i, (P i).IsPath) → (∀ i, a i ≠ b i) →
        (∀ i j, i ≠ j → walkVertices (P i) ∩ walkVertices (P j) ⊆ {a i, b i} ∩ {a j, b j}) →
        Disjoint (range a ∪ range b) A.compass.verts →
        ∀ active : Set I,
          (∀ i ∉ active, Disjoint (walkVertices (P i)) A.compass.verts) →
          (∀ i ∈ active, 3 ≤ (P i).length ∧ (P i).getVert 1 ∉ A.compass.verts ∧
            (P i).getVert ((P i).length - 1) ∉ A.compass.verts) →
          ∃ W : ∀ i, G.Walk (a i) (b i),
            (∀ i, (W i).IsPath) ∧ (∀ i ∉ active, W i = P i) ∧
            (∀ i, walkVertices (W i) ∩ (range a ∪ range b) = {a i, b i}) ∧
            (∀ i j, i ≠ j → walkVertices (W i) ∩ walkVertices (W j) ⊆ {a i, b i} ∩ {a j, b j}) ∧
            (A.image (⨆ i, (W i).toSubgraph) ∩ A.middleFive (hp₀.trans hp) ⊆
              ⋃ j, A.image (A.rail j).toSubgraph) ∧
            (⨆ i, (W i).toSubgraph) ≤ (⨆ i, (P i).toSubgraph) ⊔ A.compass := by
  obtain ⟨p₀, q₀, hp₀, hq₀, comb⟩ := receiver_comb_stripped_chains gst k
  refine ⟨p₀, q₀, hp₀, hq₀, ?_⟩
  intro I V _ _ G p q hp hq A a b P size simple ne meet outside active frozen padded
  classical
  let J := range a ∪ range b
  let F := ⋃ i : {i // i ∉ active}, walkVertices (P i.val)
  have internal (i : I) {n : ℕ} (hn : 0 < n) (ht : n < (P i).length) :
      (P i).getVert n ∉ ({a i, b i} : Set V) := by
    rintro (ha | hb)
    · exact hn.ne' ((simple i).getVert_injOn ht.le (Nat.zero_le _) (ha.trans (P i).getVert_zero.symm))
    · exact ht.ne ((simple i).getVert_injOn ht.le (show (P i).length ≤ (P i).length from le_rfl)
        (hb.trans (P i).getVert_length.symm))
  have noJ (i : I) {n : ℕ} (hn : 0 < n) (ht : n < (P i).length) : (P i).getVert n ∉ J := by
    rintro (⟨j, h⟩ | ⟨j, h⟩)
    · by_cases he : i = j
      · subst j
        exact internal i hn ht (Or.inl h.symm)
      · exact internal i hn ht (meet i j he ⟨Walk.getVert_mem_support _ _, h ▸ (P j).start_mem_support⟩).1
    · by_cases he : i = j
      · subst j
        exact internal i hn ht (Or.inr h.symm)
      · exact internal i hn ht (meet i j he ⟨Walk.getVert_mem_support _ _, h ▸ (P j).end_mem_support⟩).1
  have safe (i : active) {n : ℕ} (hn : 0 < n) (ht : n < (P i.val).length) :
      (P i.val).getVert n ∉ J ∪ F := by
    rintro (hJ | hF)
    · exact noJ i.val hn ht hJ
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hF
      have hn' : i.val ≠ j.val := fun eq => j.2 (eq ▸ i.2)
      exact internal i.val hn ht (meet i.val j.val hn' ⟨Walk.getVert_mem_support _ _, hj⟩).1
  let f (i : active) := (P i.val).getVert 1
  let g (i : active) := (P i.val).getVert ((P i.val).length - 1)
  have length (i : active) : 3 ≤ (P i.val).length := (padded i.val i.2).1
  have fInj : Function.Injective f := by
    intro i j h
    by_contra he
    have hj : f i ∈ walkVertices (P j.val) := h.symm ▸ Walk.getVert_mem_support _ _
    have len := length i
    exact internal i.val (by decide) (by omega)
      (meet i.val j.val (fun eq => he (Subtype.ext eq)) ⟨Walk.getVert_mem_support _ _, hj⟩).1
  let X := range f
  let Y := range g
  let e : active ≃ X := Equiv.ofBijective (fun i => ⟨f i, mem_range_self i⟩)
    ⟨fun _ _ h => fInj (congrArg Subtype.val h), by rintro ⟨x, i, rfl⟩; exact ⟨i, rfl⟩⟩
  have f_eq (x : X) : f (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have limits (i : active) : 1 ≤ (P i.val).length - 1 ∧ (P i.val).length - 1 ≤ (P i.val).length := by
    have := length i
    omega
  choose Q path support qEdges using fun i : active => indexed_path_segment_with_edges (P i.val) (simple i.val)
    (limits i).1 (limits i).2
  have qIn (i : active) {v : V} (h : v ∈ (Q i).support) :
      ∃ n : ℕ, 0 < n ∧ n < (P i.val).length ∧ (P i.val).getVert n = v := by
    obtain ⟨n, hn, he⟩ := (support i) ▸ (show v ∈ walkVertices (Q i) from h)
    have := length i
    exact ⟨n, by have := hn.1; omega, by have := hn.2; omega, he⟩
  let L : SourceLinkage G X Y := {
    finish := g ∘ e.symm
    finish_mem := fun x => mem_range_self (e.symm x)
    walk := fun x => (Q (e.symm x)).copy (f_eq x) rfl
    isPath := fun x => (Walk.isPath_copy _ _ _).2 (path (e.symm x))
    disjoint := by
      intro x y hx
      refine disjoint_left.2 ?_
      intro z hz hz'
      change z ∈ ((Q (e.symm x)).copy _ _).support at hz
      change z ∈ ((Q (e.symm y)).copy _ _).support at hz'
      rw [Walk.support_copy] at hz hz'
      obtain ⟨n, hn, hn', rfl⟩ := qIn (e.symm x) hz
      obtain ⟨m, _, _, hm⟩ := qIn (e.symm y) hz'
      exact internal (e.symm x).val hn hn'
        (meet _ _ (fun eq => hx (e.symm.injective (Subtype.ext eq)))
          ⟨Walk.getVert_mem_support _ _, hm ▸ Walk.getVert_mem_support _ _⟩).1 }
  have sizeX : X.ncard ≤ k := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_coe_set_eq]
    exact (ncard_le_ncard (subset_univ active)).trans (by simpa only [ncard_univ] using size)
  have disjointXY : Disjoint X Y := by
    refine disjoint_left.2 ?_
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    by_cases he : i = j
    · subst j
      have bad := (simple i.val).getVert_injOn (show 1 ≤ (P i.val).length from by have := length i; omega)
        (limits i).2 h.symm
      have := length i
      omega
    · have len := length i
      have occ : f i ∈ (P j.val).support := h ▸ (P j.val).getVert_mem_support ((P j.val).length - 1)
      exact internal i.val (n := 1) (by decide) (by omega)
        (meet i.val j.val (fun eq => he (Subtype.ext eq))
          ⟨(P i.val).getVert_mem_support 1, occ⟩).1
  have outsideXY : Disjoint (X ∪ Y) A.compass.verts := by
    refine disjoint_left.2 ?_
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (padded i.val i.2).2.1
    · exact (padded i.val i.2).2.2
  have outsideJF : Disjoint (J ∪ F) A.compass.verts := by
    refine disjoint_left.2 ?_
    rintro x (hx | hx) hA
    · exact disjoint_left.1 outside hx hA
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact disjoint_left.1 (frozen i.val i.2) hi hA
  have outsideL : Disjoint (J ∪ F) L.carrier.verts := by
    refine disjoint_left.2 ?_
    intro x hx hx'
    rw [SourceLinkage.carrier, Subgraph.verts_iSup] at hx'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    have hs := ((L.walk i).mem_verts_toSubgraph).1 hi
    change x ∈ ((Q (e.symm i)).copy (f_eq i) rfl).support at hs
    rw [Walk.support_copy] at hs
    obtain ⟨n, hn, ht, rfl⟩ := qIn (e.symm i) hs
    exact safe (e.symm i) hn ht hx
  have firstEdge (x : X) : G.Adj (a (e.symm x).val) x.val := by
    rw [← f_eq x, show a (e.symm x).val = (P (e.symm x).val).getVert 0 from (P _).getVert_zero.symm]
    exact (P _).adj_getVert_succ (by have := length (e.symm x); omega)
  have lastEdge (x : X) : G.Adj (L.finish x) (b (e.symm x).val) := by
    have len := length (e.symm x)
    have h := (P (e.symm x).val).adj_getVert_succ (i := (P (e.symm x).val).length - 1) (by omega)
    rw [show (P (e.symm x).val).length - 1 + 1 = (P (e.symm x).val).length by omega,
      Walk.getVert_length] at h
    exact h
  obtain ⟨R, U, _, carried, belt, pathU, supportU, avoidU, _, edgeU, uEdges⟩ :=
    comb hp hq A L sizeX disjointXY outsideXY J F outsideJF outsideL
      (a ∘ Subtype.val ∘ e.symm) (b ∘ Subtype.val ∘ e.symm)
      (fun i => Or.inl (mem_range_self (e.symm i).val)) (fun i => Or.inr (mem_range_self (e.symm i).val))
      (fun i => ne (e.symm i).val) firstEdge lastEdge
  let lifted (i : I) (hi : i ∈ active) : G.Walk (a i) (b i) :=
    (U (e ⟨i, hi⟩)).copy (congrArg (fun j : active => a j.val) (e.symm_apply_apply ⟨i, hi⟩))
      (congrArg (fun j : active => b j.val) (e.symm_apply_apply ⟨i, hi⟩))
  let W (i : I) := if hi : i ∈ active then lifted i hi else P i
  have liftedSupport (i : I) (hi : i ∈ active) (x : V) :
      x ∈ walkVertices (W i) ↔ x = a i ∨ x = b i ∨ x ∈ (R.walk (e ⟨i, hi⟩)).support := by
    change x ∈ (W i).support ↔ _
    simpa [W, lifted, hi, Walk.support_copy, Function.comp_apply] using supportU (e ⟨i, hi⟩) x
  have oldOnly (i : I) {x : V} (h : x ∈ walkVertices (P i)) (hx : x ∈ J) : x ∈ ({a i, b i} : Set V) := by
    obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.1 h
    by_cases he : n = 0
    · exact Or.inl (he ▸ (P i).getVert_zero)
    by_cases ht : n = (P i).length
    · exact Or.inr (ht ▸ (P i).getVert_length)
    exact (noJ i (Nat.pos_of_ne_zero he) (lt_of_le_of_ne hn ht) hx).elim
  have endpoints (i : I) : walkVertices (W i) ∩ J = {a i, b i} := by
    refine subset_antisymm (fun x hx => ?_) ?_
    · by_cases hi : i ∈ active
      · rcases (liftedSupport i hi x).1 hx.1 with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (avoidU _ _ h (Or.inl hx.2)).elim
      · exact oldOnly i ((dite_eq_right hi : W i = P i) ▸ hx.1) hx.2
    · rintro x (rfl | rfl)
      · exact ⟨(W i).start_mem_support, Or.inl (mem_range_self i)⟩
      · exact ⟨(W i).end_mem_support, Or.inr (mem_range_self i)⟩
  have pair (i j : I) (hij : i ≠ j) :
      walkVertices (W i) ∩ walkVertices (W j) ⊆ {a i, b i} ∩ {a j, b j} := by
    intro x hx
    by_cases inJ : x ∈ J
    · exact ⟨endpoints i ▸ ⟨hx.1, inJ⟩, endpoints j ▸ ⟨hx.2, inJ⟩⟩
    have fresh (i : I) (hi : i ∈ active) (hx' : x ∈ walkVertices (W i)) : x ∈ (R.walk (e ⟨i, hi⟩)).support :=
      ((liftedSupport i hi x).1 hx').resolve_left (fun he => inJ (Or.inl ⟨i, he.symm⟩))
        |>.resolve_left (fun he => inJ (Or.inr ⟨i, he.symm⟩))
    by_cases hi : i ∈ active <;> by_cases hj : j ∈ active
    · exact (disjoint_left.1 (R.disjoint (fun he => hij (congrArg Subtype.val (e.injective he))))
        (fresh i hi hx.1) (fresh j hj hx.2)).elim
    · exact (avoidU _ _ (fresh i hi hx.1) (Or.inr (mem_iUnion.2 ⟨⟨j, hj⟩,
        (dite_eq_right hj : W j = P j) ▸ hx.2⟩))).elim
    · exact (avoidU _ _ (fresh j hj hx.2) (Or.inr (mem_iUnion.2 ⟨⟨i, hi⟩,
        (dite_eq_right hi : W i = P i) ▸ hx.1⟩))).elim
    · exact meet i j hij ⟨(dite_eq_right hi : W i = P i) ▸ hx.1, (dite_eq_right hj : W j = P j) ▸ hx.2⟩
  refine ⟨W, ?_, fun i hi => dite_eq_right hi, endpoints, pair, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ active
    · have h : (lifted i hi).IsPath := (Walk.isPath_copy _ _ _).2 (pathU (e ⟨i, hi⟩))
      simpa only [W, dite_eq_left hi] using h
    · simpa only [W, dite_eq_right hi] using simple i
  · apply subset_trans ?_ belt
    apply inter_subset_inter_left
    rintro z (⟨x, ⟨hx, hxA⟩, rfl⟩ | hz)
    · rw [Subgraph.verts_iSup] at hx
      obtain ⟨i, hx⟩ := mem_iUnion.1 hx
      have hs := (W i).mem_verts_toSubgraph.1 hx
      by_cases hi : i ∈ active
      · rcases (liftedSupport i hi x).1 hs with h | h | h
        · exact (disjoint_left.1 outside (Or.inl ⟨i, h.symm⟩) hxA).elim
        · exact (disjoint_left.1 outside (Or.inr ⟨i, h.symm⟩) hxA).elim
        · exact Or.inl ⟨x, ⟨Subgraph.verts_mono (le_iSup (fun j : X => (R.walk j).toSubgraph) _)
              ((R.walk _).mem_verts_toSubgraph.2 h), hxA⟩, rfl⟩
      · exact (disjoint_left.1 (frozen i hi) ((dite_eq_right hi : W i = P i) ▸ hs) hxA).elim
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hz
      obtain ⟨y, hy⟩ := mem_iUnion.1 hx
      obtain ⟨⟨eW, eA⟩, onLine⟩ := mem_iUnion.1 hy
      obtain ⟨i, ei⟩ := Subgraph.iSup_adj.1 eW
      by_cases hi : i ∈ active
      · have ei' : (U (e ⟨i, hi⟩)).toSubgraph.Adj x y := by
          simpa [W, hi, lifted, walk_copy_subgraph] using ei
        have new := edgeU _ ei'
          (fun h => disjoint_left.1 outside h (A.compass.edge_vert eA))
          (fun h => disjoint_left.1 outside h (A.compass.edge_vert eA.symm))
        exact Or.inr (mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨y, mem_iUnion.2
          ⟨⟨Subgraph.iSup_adj.2 ⟨e ⟨i, hi⟩, new⟩, eA⟩, onLine⟩⟩⟩)
      · have hs := Walk.mem_support_of_adj_toSubgraph ei
        exact (disjoint_left.1 (frozen i hi) ((dite_eq_right hi : W i = P i) ▸ hs) (A.compass.edge_vert eA)).elim
  · refine iSup_le fun i => ?_
    by_cases hi : i ∈ active
    · let j := e ⟨i, hi⟩
      have endEq : (e.symm j).val = i := congrArg (fun x : active => x.val) (e.symm_apply_apply ⟨i, hi⟩)
      refine (Walk.toSubgraph_le_iff ((W i).not_nil_of_ne (ne i))).2 fun ed hed => ?_
      by_cases hc : ed ∈ A.compass.edgeSet
      · exact Subgraph.edgeSet_mono le_sup_right hc
      have hu : ed ∈ (U j).edgeSet := by
        change ed ∈ (W i).edges at hed
        change ed ∈ (U j).edges
        simpa only [W, dite_eq_left hi, lifted, j, Walk.edges_copy] using hed
      have old : ed ∈ (⨆ i, (P i).toSubgraph).edgeSet := by
        rcases uEdges j ed hu with h | h | h
        · have hs := (carried ⟨Subgraph.edgeSet_mono
              (le_iSup (fun k : X => (R.walk k).toSubgraph) j)
              (Walk.edgeSet_toSubgraph _ ▸ h), hc⟩).1
          rw [SourceLinkage.carrier, Subgraph.edgeSet_iSup] at hs
          obtain ⟨k, hk⟩ := mem_iUnion.1 hs
          have onQ : ed ∈ (Q (e.symm k)).edgeSet := by
            rw [Walk.edgeSet_toSubgraph] at hk
            change ed ∈ ((Q (e.symm k)).copy (f_eq k) rfl).edges at hk
            change ed ∈ (Q (e.symm k)).edges
            simpa only [Walk.edges_copy] using hk
          exact Subgraph.edgeSet_mono (le_iSup (fun i => (P i).toSubgraph) (e.symm k).val)
            (Walk.edgeSet_toSubgraph _ ▸ qEdges (e.symm k) onQ)
        · have h' : ed = s(a i, (P i).getVert 1) := by
            rw [← f_eq j] at h
            change ed = s(a (e.symm j).val, (P (e.symm j).val).getVert 1) at h
            exact h.trans (congrArg (fun k : I => s(a k, (P k).getVert 1)) endEq)
          exact Subgraph.edgeSet_mono (le_iSup (fun i => (P i).toSubgraph) i)
            (h'.symm ▸ Subgraph.mem_edgeSet.2
              (show (P i).toSubgraph.Adj (a i) ((P i).getVert 1) by
                simpa only [Walk.getVert_zero, Nat.zero_add] using
                  (P i).toSubgraph_adj_getVert (i := 0) (by have := padded i hi; omega)))
        · have h' : ed = s((P i).getVert ((P i).length - 1), b i) := by
            change ed = s((P (e.symm j).val).getVert ((P (e.symm j).val).length - 1), b (e.symm j).val) at h
            exact h.trans (congrArg (fun k : I => s((P k).getVert ((P k).length - 1), b k)) endEq)
          have he := (P i).toSubgraph_adj_getVert (i := (P i).length - 1) (by have := padded i hi; omega)
          rw [Nat.sub_add_cancel (show 1 ≤ (P i).length by have := padded i hi; omega),
            Walk.getVert_length] at he
          exact Subgraph.edgeSet_mono (le_iSup (fun i => (P i).toSubgraph) i)
            (h'.symm ▸ Subgraph.mem_edgeSet.2 he)
      exact Subgraph.edgeSet_mono le_sup_left old
    · rw [show W i = P i from dite_eq_right hi]
      exact (le_iSup (fun i => (P i).toSubgraph) i).trans le_sup_left

end Paper2.HighTangle
