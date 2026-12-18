import PaperFour

namespace PaperFour.LowLink
open C21 C21.Graph Finset
open scoped Classical
theorem low_link_nonnbr_card (G : Graph) {T : Finset (Fin G.n)} {w : Fin G.n}
    (hw : w ∈ T) (hT : T.card = 7) (hdeg : (T ∩ G.neighbours w).card ≤ 3) :
    3 ≤ (T \ insert w (T ∩ G.neighbours w)).card := by
  have hnot : w ∉ T ∩ G.neighbours w := by
    intro hmem
    exact G.graph.loopless.irrefl w ((mem_neighbours G w w).mp (mem_of_mem_inter_right hmem))
  have hsub : insert w (T ∩ G.neighbours w) ⊆ T := by
    intro x hx
    rcases mem_insert.mp hx with hEq | hx
    · rw [hEq]; exact hw
    · exact mem_of_mem_inter_left hx
  have hinter :
      insert w (T ∩ G.neighbours w) ∩ T = insert w (T ∩ G.neighbours w) :=
    subset_antisymm inter_subset_left (subset_inter (subset_refl _) hsub)
  rw [card_sdiff, hinter, card_insert_of_notMem hnot, hT]
  apply Nat.le_sub_of_add_le
  have h4 : (T ∩ G.neighbours w).card + 1 ≤ 4 := Nat.add_le_add_right hdeg 1
  calc
    3 + ((T ∩ G.neighbours w).card + 1) = (T ∩ G.neighbours w).card + 1 + 3 := Nat.add_comm _ _
    _ ≤ 4 + 3 := Nat.add_le_add_right h4 3
    _ = 7 := rfl
theorem low_link_nonnbr_clique (G : Graph) {T : Finset (Fin G.n)} {w : Fin G.n}
    (hw : w ∈ T)
    (htriple : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
      G.graph.Adj x y ∨ G.graph.Adj x z ∨ G.graph.Adj y z)
    {x y : Fin G.n}
    (hx : x ∈ T \ insert w (T ∩ G.neighbours w))
    (hy : y ∈ T \ insert w (T ∩ G.neighbours w))
    (hxy : x ≠ y) : G.graph.Adj x y := by
  have hxT : x ∈ T := (mem_sdiff.mp hx).1
  have hyT : y ∈ T := (mem_sdiff.mp hy).1
  have hxI : x ∉ insert w (T ∩ G.neighbours w) := (mem_sdiff.mp hx).2
  have hyI : y ∉ insert w (T ∩ G.neighbours w) := (mem_sdiff.mp hy).2
  have hxw : x ≠ w := fun h => hxI (mem_insert.mpr (Or.inl h))
  have hyw : y ≠ w := fun h => hyI (mem_insert.mpr (Or.inl h))
  have hxn : ¬ G.graph.Adj w x := fun h =>
    hxI (mem_insert.mpr (Or.inr (mem_inter.mpr ⟨hxT, (mem_neighbours G w x).mpr h⟩)))
  have hyn : ¬ G.graph.Adj w y := fun h =>
    hyI (mem_insert.mpr (Or.inr (mem_inter.mpr ⟨hyT, (mem_neighbours G w y).mpr h⟩)))
  rcases htriple w hw x hxT y hyT (Ne.symm hxw) (Ne.symm hyw) hxy with hwx | hwy | hxyadj
  · exact absurd hwx hxn
  · exact absurd hwy hyn
  · exact hxyadj
theorem low_link_partition_card (G : Graph) {T : Finset (Fin G.n)} {w : Fin G.n}
    (hw : w ∈ T) (hT : T.card = 7) :
    (T \ insert w (T ∩ G.neighbours w)).card + (T ∩ G.neighbours w).card = 6 := by
  set N := T ∩ G.neighbours w
  have hwN : w ∉ N := by
    intro h
    exact G.graph.irrefl ((mem_neighbours G w w).1 (mem_of_mem_inter_right h))
  have hsub : insert w N ⊆ T := insert_subset hw (inter_subset_left : N ⊆ T)
  have hcard := card_sdiff_add_card_eq_card hsub
  rw [hT, card_insert_of_notMem hwN] at hcard
  omega
theorem low_link_large_clique_witness (G : Graph) {S : Finset (Fin G.n)}
    (hclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.graph.Adj x y)
    (hcard : 4 ≤ S.card) :
    ∃ A B : Finset (Fin G.n), A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ A.card = 3 ∧
      B.card = 1 ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun v => v ∈ B) x y) ∧
      (∀ x ∈ A, ∃ y ∈ B, G.graph.Adj x y) := by
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos 3) hcard)
  have hBsub : ({b} : Finset (Fin G.n)) ⊆ S := Finset.singleton_subset_iff.mpr hb
  have hinter : ({b} : Finset (Fin G.n)) ∩ S = {b} := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_inter.mp hx).1
    · intro hx
      have hx' : x = b := Finset.mem_singleton.mp hx
      rw [hx']
      exact Finset.mem_inter.mpr ⟨Finset.mem_singleton_self b, hb⟩
  have h1 : 1 ≤ S.card := Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨b, hb⟩)
  have hrest : 3 ≤ (S \ {b}).card := by
    rw [Finset.card_sdiff, hinter, Finset.card_singleton, Nat.le_sub_iff_add_le h1]
    exact hcard
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hrest
  have hAS : A ⊆ S := by
    intro x hx
    exact (Finset.mem_sdiff.mp (hAsub hx)).1
  refine ⟨A, {b}, hAS, hBsub, ?_, hAcard, Finset.card_singleton b, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_singleton_right]
    intro hbA
    exact (Finset.mem_sdiff.mp (hAsub hbA)).2 (Finset.mem_singleton_self b)
  · intro x hx y hy hxy
    exact hclique x (hAS hx) y (hAS hy) hxy
  · intro x hx y hy
    have hx' : x = b := Finset.mem_singleton.mp hx
    have hy' : y = b := Finset.mem_singleton.mp hy
    rw [hx', hy']
    exact Within.refl (Finset.mem_singleton_self b)
  · intro x hx
    have hxb : x ≠ b := by
      intro hxb
      rw [hxb] at hx
      exact (Finset.mem_sdiff.mp (hAsub hx)).2 (Finset.mem_singleton_self b)
    exact ⟨b, Finset.mem_singleton_self b, hclique x (hAS hx) b hb hxb⟩
theorem low_link_large_nonnbr_witness (G : Graph) {T : Finset (Fin G.n)} {w : Fin G.n}
    (hw : w ∈ T)
    (htriple : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
      G.graph.Adj x y ∨ G.graph.Adj x z ∨ G.graph.Adj y z)
    (hcard : 4 ≤ (T \ insert w (T ∩ G.neighbours w)).card) :
    ∃ A B : Finset (Fin G.n), A ⊆ T ∧ B ⊆ T ∧ Disjoint A B ∧ A.card = 3 ∧
      B.card ≤ 3 ∧ B.Nonempty ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun v => v ∈ B) x y) ∧
      (∀ x ∈ A, ∃ y ∈ B, G.graph.Adj x y) := by
  have hclique : ∀ x ∈ T \ insert w (T ∩ G.neighbours w),
      ∀ y ∈ T \ insert w (T ∩ G.neighbours w), x ≠ y → G.graph.Adj x y :=
    fun x hx y hy hxy => low_link_nonnbr_clique G hw htriple hx hy hxy
  obtain ⟨A, B, hAS, hBS, hdis, hAc, hBc, hAcl, hBcon, hlink⟩ :=
    low_link_large_clique_witness G hclique hcard
  refine ⟨A, B, ?_, ?_, hdis, hAc, ?_, ?_, hAcl, hBcon, hlink⟩
  · intro x hx
    exact (mem_sdiff.mp (hAS hx)).1
  · intro x hx
    exact (mem_sdiff.mp (hBS hx)).1
  · rw [hBc]; decide
  · obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hBc
    rw [hb]
    exact Finset.singleton_nonempty b
theorem low_link_nbr_clique_witness (G : Graph) {T : Finset (Fin G.n)} {w : Fin G.n}
    (hw : w ∈ T) {N : Finset (Fin G.n)} (hNdef : N = T ∩ G.neighbours w)
    (hcard : N.card = 3) (hclique : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → G.graph.Adj x y) :
    ∃ A B : Finset (Fin G.n), A ⊆ T ∧ B ⊆ T ∧ Disjoint A B ∧ A.card = 3 ∧
      B.card ≤ 3 ∧ B.Nonempty ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun v => v ∈ B) x y) ∧
      (∀ x ∈ A, ∃ y ∈ B, G.graph.Adj x y) := by
  refine ⟨N, {w}, ?_, ?_, ?_, hcard, ?_, ?_, hclique, ?_, ?_⟩
  · rw [hNdef]
    exact inter_subset_left
  · exact singleton_subset_iff.mpr hw
  · rw [disjoint_singleton_right]
    intro hwn
    have hwneigh : w ∈ G.neighbours w := by
      rw [hNdef] at hwn
      exact mem_of_mem_inter_right hwn
    exact G.graph.loopless.irrefl w ((G.mem_neighbours w w).mp hwneigh)
  · rw [card_singleton]
    omega
  · exact singleton_nonempty w
  · intro x hx y hy
    have hxw : x = w := mem_singleton.mp hx
    have hyw : y = w := mem_singleton.mp hy
    rw [hxw, hyw]
    exact Within.refl (mem_singleton_self w)
  · intro x hx
    refine ⟨w, mem_singleton_self w, ?_⟩
    have hxneigh : x ∈ G.neighbours w := by
      rw [hNdef] at hx
      exact mem_of_mem_inter_right hx
    exact ((G.mem_neighbours w x).mp hxneigh).symm
theorem low_link_nbr_nonclique_witness (G : Graph) {T : Finset (Fin G.n)} {w : Fin G.n}
    (hw : w ∈ T)
    (htriple : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
      G.graph.Adj x y ∨ G.graph.Adj x z ∨ G.graph.Adj y z)
    {N : Finset (Fin G.n)} (hNdef : N = T ∩ G.neighbours w)
    {S : Finset (Fin G.n)} (hSdef : S = T \ insert w N)
    (hScard : S.card = 3)
    {x y : Fin G.n} (hx : x ∈ N) (hy : y ∈ N) (hxy : x ≠ y) (hnon : ¬ G.graph.Adj x y) :
    ∃ A B : Finset (Fin G.n), A ⊆ T ∧ B ⊆ T ∧ Disjoint A B ∧ A.card = 3 ∧
      B.card ≤ 3 ∧ B.Nonempty ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun v => v ∈ B) x y) ∧
      (∀ x ∈ A, ∃ y ∈ B, G.graph.Adj x y) := by
  have hxN : x ∈ T ∩ G.neighbours w := by simpa [hNdef] using hx
  have hyN : y ∈ T ∩ G.neighbours w := by simpa [hNdef] using hy
  have hxT : x ∈ T := mem_of_mem_inter_left hxN
  have hyT : y ∈ T := mem_of_mem_inter_left hyN
  have hxAdj : G.graph.Adj w x := (mem_neighbours G w x).mp (mem_of_mem_inter_right hxN)
  have hyAdj : G.graph.Adj w y := (mem_neighbours G w y).mp (mem_of_mem_inter_right hyN)
  have hxne : x ≠ w := hxAdj.ne.symm
  have hyne : y ≠ w := hyAdj.ne.symm
  refine ⟨S, ({x, y, w} : Finset (Fin G.n)), ?_, ?_, ?_, hScard, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSdef]
    exact sdiff_subset
  · intro b hb
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with hb | hb | hb
    · rw [hb]
      exact hxT
    · rw [hb]
      exact hyT
    · rw [hb]
      exact hw
  · rw [disjoint_left]
    intro a ha hb
    rw [hSdef] at ha
    have haOut : a ∉ insert w N := (mem_sdiff.mp ha).2
    simp only [mem_insert, mem_singleton] at hb
    rcases hb with hb | hb | hb
    · rw [hb] at haOut
      exact haOut (mem_insert_of_mem hx)
    · rw [hb] at haOut
      exact haOut (mem_insert_of_mem hy)
    · rw [hb] at haOut
      exact haOut (mem_insert_self w N)
  · have hy_not : y ∉ ({w} : Finset (Fin G.n)) := by
      intro hym
      simp only [mem_singleton] at hym
      exact hyne hym
    have hx_not : x ∉ insert y ({w} : Finset (Fin G.n)) := by
      intro hxm
      simp only [mem_insert, mem_singleton] at hxm
      rcases hxm with hxm | hxm
      · exact hxy hxm
      · exact hxne hxm
    have hcard : (insert x (insert y ({w} : Finset (Fin G.n)))).card = 3 := by
      rw [card_insert_of_notMem hx_not, card_insert_of_notMem hy_not, card_singleton]
    exact hcard.le
  · exact ⟨w, by simp⟩
  · intro a ha b hb hab
    rw [hSdef, hNdef] at ha hb
    exact low_link_nonnbr_clique G hw htriple ha hb hab
  · intro u hu v hv
    have hub : ∀ t, t ∈ ({x, y, w} : Finset (Fin G.n)) →
        Within G.graph (fun v => v ∈ ({x, y, w} : Finset (Fin G.n))) t w := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with ht | ht | ht
      · rw [ht]
        exact Within.step (Within.refl (show x ∈ ({x, y, w} : Finset (Fin G.n)) by simp))
          hxAdj.symm (show w ∈ ({x, y, w} : Finset (Fin G.n)) by simp)
      · rw [ht]
        exact Within.step (Within.refl (show y ∈ ({x, y, w} : Finset (Fin G.n)) by simp))
          hyAdj.symm (show w ∈ ({x, y, w} : Finset (Fin G.n)) by simp)
      · rw [ht]
        exact Within.refl (show w ∈ ({x, y, w} : Finset (Fin G.n)) by simp)
    exact Within.trans (hub u hu) (Within.reverse (hub v hv))
  · intro a ha
    rw [hSdef, hNdef] at ha
    have haT : a ∈ T := (mem_sdiff.mp ha).1
    have haOut : a ∉ insert w (T ∩ G.neighbours w) := (mem_sdiff.mp ha).2
    have hax : a ≠ x := by
      intro h
      apply haOut
      rw [h]
      exact mem_insert_of_mem hxN
    have hay : a ≠ y := by
      intro h
      apply haOut
      rw [h]
      exact mem_insert_of_mem hyN
    rcases htriple a haT x hxT y hyT hax hay hxy with haxa | haya | hxya
    · exact ⟨x, by simp, haxa⟩
    · exact ⟨y, by simp, haya⟩
    · exact absurd hxya hnon
theorem low_link_witness : ∀ (G : Graph) (T : Finset (Fin G.n)), T.card = 7 →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z →
      G.graph.Adj x y ∨ G.graph.Adj x z ∨ G.graph.Adj y z) →
    ∀ w ∈ T, (T ∩ G.neighbours w).card ≤ 3 →
    ∃ A B : Finset (Fin G.n), A ⊆ T ∧ B ⊆ T ∧ Disjoint A B ∧ A.card = 3 ∧
      B.card ≤ 3 ∧ B.Nonempty ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun v => v ∈ B) x y) ∧
      (∀ x ∈ A, ∃ y ∈ B, G.graph.Adj x y) := by
  intro G T hT htriple w hw hdeg
  set N := T ∩ G.neighbours w with hNdef
  set S := T \ insert w N with hSdef
  have hSge : 3 ≤ S.card := by
    rw [hSdef, hNdef]
    exact low_link_nonnbr_card G hw hT hdeg
  have hpart : S.card + N.card = 6 := by
    rw [hSdef, hNdef]
    exact low_link_partition_card G hw hT
  by_cases hlarge : 4 ≤ S.card
  · rw [hSdef, hNdef] at hlarge
    exact low_link_large_nonnbr_witness G hw htriple hlarge
  · have hScard : S.card = 3 :=
      le_antisymm (Nat.le_of_lt_succ (Nat.not_le.mp hlarge)) hSge
    have hsum : 3 + N.card = 6 := by
      rw [← hScard]
      exact hpart
    have hNeq : 3 + N.card = 3 + 3 := by
      rw [hsum]
    have hNcard : N.card = 3 := Nat.add_left_cancel hNeq
    by_cases hclique : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → G.graph.Adj x y
    · exact low_link_nbr_clique_witness G hw hNdef hNcard hclique
    · push Not at hclique
      obtain ⟨x, hx, hyrest⟩ := hclique
      obtain ⟨y, hy, hxy, hnon⟩ := hyrest
      exact low_link_nbr_nonclique_witness G hw htriple hNdef hSdef hScard hx hy hxy hnon

end PaperFour.LowLink

#print axioms PaperFour.LowLink.low_link_witness
