import PaperFour.SpareContradiction
import PaperFour.SparePacking
import PaperFour.SpareArmPairBlock

namespace PaperFour.DenseSpareWitnessClose
open C21 C21.Graph Finset
open scoped Classical
theorem dense_spare_witness_close : ∀ (G : Graph) (T A B X Y : Finset (Fin G.n)) (r : Fin G.n), G.Critical → KConnected 7 G → T.card = 7 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → (G.Separated A B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧ (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧ (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧ (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧ (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t)) → (X.card = 3 ∧ Y.card = 4 ∧ Disjoint X Y ∧ X ∪ Y = T ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.graph.Adj x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → G.graph.Adj x y) ∧ r ∈ Y ∧ ∀ x ∈ X, ∀ y ∈ Y, G.graph.Adj x y → y = r) → let linked := fun a b c d : Fin G.n => ∃ L R : Finset (Fin G.n), L ⊆ B ∪ T ∧ R ⊆ B ∪ T ∧ Disjoint L R ∧ L ∩ T = {a,b} ∧ R ∩ T = {c,d} ∧ (∀ u ∈ L, ∀ v ∈ L, Within G.graph (fun z => z ∈ L) u v) ∧ (∀ u ∈ R, ∀ v ∈ R, Within G.graph (fun z => z ∈ R) u v); (∀ a b c d i j k : Fin G.n, [a,b,c,d,i,j,k].Nodup → ({a,b,c,d,i,j,k} : Finset (Fin G.n)) = T → ¬ linked a b c d → ¬ G.graph.Adj i j → G.graph.Adj a c ∧ G.graph.Adj a d ∧ G.graph.Adj b c ∧ G.graph.Adj b d) → False := by
  classical
  intro G T A B X Y r hcrit hconn hT hind hside hshape
  dsimp only
  intro hgeom
  have hs := hside
  obtain ⟨hsep, hA, hB, hpart, hAc, hBc, hAt, hBt⟩ := hs
  have hbmem (v : Fin G.n) :
      v ∈ G.boundary B ↔ v ∉ B ∧ ∃ b ∈ B, G.graph.Adj b v := by
    simpa only [C21.Graph.boundary, vertexBoundary] using
      (mem_vertexBoundary G.graph B v)
  have hboundary : G.boundary B = T := by
    ext v
    rw [hbmem, hpart v]
    constructor
    · rintro ⟨hvB, b, hb, he⟩
      exact ⟨fun hvA => hsep.2 v hvA b hb he.symm, hvB⟩
    · rintro ⟨hvA, hvB⟩
      exact ⟨hvB, hBt v ((hpart v).2 ⟨hvA, hvB⟩)⟩
  refine PaperFour.SpareContradiction.spare_contradiction G T A B X Y r
    hconn hside hshape ?_ ?_
  · intro a b c x y u v hn ht hab _ _ hxv
    have hn' : [x, y, u, v, a, b, c].Nodup := by
      simp [List.nodup_cons, List.mem_cons, ne_comm] at hn ⊢
      tauto
    have ht' : ({x, y, u, v, a, b, c} : Finset (Fin G.n)) = T := by
      rw [← hboundary, ← ht]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    by_contra hno
    have hcross := hgeom x y u v a b c hn' ht' (by
      intro hlink
      apply hno
      simpa only [hboundary] using hlink) hab
    exact hxv hcross.2.1
  · intro x y C hp i j k hijk hrk hlink
    have hlinkT : ∃ L R : Finset (Fin G.n),
        L ⊆ B ∪ T ∧ R ⊆ B ∪ T ∧ Disjoint L R ∧
        L ∩ T = {x i, y i} ∧ R ∩ T = {x j, y j} ∧
        (∀ u ∈ L, ∀ v ∈ L, Within G.graph (fun z => z ∈ L) u v) ∧
        (∀ u ∈ R, ∀ v ∈ R, Within G.graph (fun z => z ∈ R) u v) := by
      simpa only [hboundary] using hlink
    obtain ⟨hxinj, hyinj, hXmem, hYmem, hC, hCd, _⟩ := hp
    obtain ⟨hX, hY, hXY, hunion, hXc, hYc, hrY, hcross⟩ := hshape
    have hij : i ≠ j := fun h => (List.nodup_cons.mp hijk).1 (by simp [h])
    have hik : i ≠ k := fun h => (List.nodup_cons.mp hijk).1 (by simp [h])
    have hjk : j ≠ k := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hijk).2).1 (by simp [h])
    have hfin3 : ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by
      intro m
      have hm := m.isLt
      have hi := i.isLt
      have hj := j.isLt
      have hk := k.isLt
      have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hik' : i.val ≠ k.val := fun h => hik (Fin.ext h)
      have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      rcases (by omega : m.val = i.val ∨ m.val = j.val ∨ m.val = k.val) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    have hxX (m : Fin 3) : x m ∈ X := (hXmem (x m)).2 ⟨m, rfl⟩
    have hyY (m : Fin 3) : y m ∈ Y.erase r := (hYmem (y m)).2 ⟨m, rfl⟩
    have hyY' (m : Fin 3) : y m ∈ Y := Finset.mem_of_mem_erase (hyY m)
    have hyr (m : Fin 3) : y m ≠ r := Finset.ne_of_mem_erase (hyY m)
    have hxy_ne (m n : Fin 3) : x m ≠ y n := by
      intro heq
      have hm : x m ∈ X := hxX m
      rw [heq] at hm
      exact Finset.disjoint_left.mp hXY hm (hyY' n)
    have hxr_ne (m : Fin 3) : x m ≠ r := by
      intro heq
      have hm : x m ∈ X := hxX m
      rw [heq] at hm
      exact Finset.disjoint_left.mp hXY hm hrY
    have hTpart : T = {x i, y i} ∪ {x j, y j} ∪ {x k, y k, r} := by
      ext v
      rw [← hunion]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (hvX | hvY)
        · obtain ⟨m, rfl⟩ := (hXmem v).1 hvX
          rcases hfin3 m with rfl | rfl | rfl <;> tauto
        · by_cases hvr : v = r
          · right; right; right; exact hvr
          · obtain ⟨m, rfl⟩ := (hYmem v).1 (Finset.mem_erase.mpr ⟨hvr, hvY⟩)
            rcases hfin3 m with rfl | rfl | rfl <;> tauto
      · rintro ((⟨rfl | rfl⟩ | ⟨rfl | rfl⟩) | ⟨rfl | rfl | rfl⟩)
        · exact Or.inl (hxX i)
        · exact Or.inr (hyY' i)
        · exact Or.inl (hxX j)
        · exact Or.inr (hyY' j)
        · exact Or.inl (hxX k)
        · exact Or.inr (hyY' k)
        · exact Or.inr hrY
    have hPQ : Disjoint ({x i, y i} : Finset (Fin G.n)) {x j, y j} := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · exact hij (hxinj h)
      · exact hxy_ne i j h
      · exact hxy_ne j i h.symm
      · exact hij (hyinj h)
    have hPD : Disjoint ({x i, y i} : Finset (Fin G.n)) {x k, y k, r} := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h | h
      · exact hik (hxinj h)
      · exact hxy_ne i k h
      · exact hxr_ne i h
      · exact hxy_ne k i h.symm
      · exact hik (hyinj h)
      · exact hyr i h
    have hQD : Disjoint ({x j, y j} : Finset (Fin G.n)) {x k, y k, r} := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl <;> rcases hv2 with h | h | h
      · exact hjk (hxinj h)
      · exact hxy_ne j k h
      · exact hxr_ne j h
      · exact hxy_ne k j h.symm
      · exact hjk (hyinj h)
      · exact hyr j h
    have hPcard : ({x i, y i} : Finset (Fin G.n)).card = 2 :=
      Finset.card_pair (hxy_ne i i)
    have hQcard : ({x j, y j} : Finset (Fin G.n)).card = 2 :=
      Finset.card_pair (hxy_ne j j)
    have hDcard : ({x k, y k, r} : Finset (Fin G.n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (hyr k)]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxy_ne k k, hxr_ne k⟩
    have hIndPair (m : Fin 3) :
        G.graph.IsIndepSet (↑({x m, y m} : Finset (Fin G.n)) : Set (Fin G.n)) := by
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      intro hadj
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact huv rfl
      · exact hyr m (hcross (x m) (hxX m) (y m) (hyY' m) hadj)
      · exact hyr m (hcross (x m) (hxX m) (y m) (hyY' m) hadj.symm)
      · exact huv rfl
    have hCall : ∀ C' : Finset (Fin G.n),
        C' = C i ∨ C' = C j ∨ C' = C k →
        C' ⊆ A ∧ C'.Nonempty ∧ ∀ u ∈ C', ∀ v ∈ C', Within G.graph (fun z => z ∈ C') u v := by
      rintro C' (rfl | rfl | rfl)
      · exact ⟨(hC i).1, (hC i).2.1, (hC i).2.2.1⟩
      · exact ⟨(hC j).1, (hC j).2.1, (hC j).2.2.1⟩
      · exact ⟨(hC k).1, (hC k).2.1, (hC k).2.2.1⟩
    have hPC : ∀ v ∈ ({x i, y i} : Finset (Fin G.n)), ∃ a ∈ C i, G.graph.Adj v a := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (hC i).2.2.2.1
      · exact (hC i).2.2.2.2
    have hQC : ∀ v ∈ ({x j, y j} : Finset (Fin G.n)), ∃ a ∈ C j, G.graph.Adj v a := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (hC j).2.2.2.1
      · exact (hC j).2.2.2.2
    have hDC : ∀ v ∈ ({x k, y k, r} : Finset (Fin G.n)), ∃ a ∈ C k, G.graph.Adj v a := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (hC k).2.2.2.1
      · exact (hC k).2.2.2.2
      · exact hrk
    exact PaperFour.SpareArmPairBlock.spare_arm_pair_block
      G A B T {x i, y i} {x j, y j} {x k, y k, r} (C i) (C j) (C k)
      hcrit hsep hpart hT hind hTpart hPQ hPD hQD hPcard hQcard hDcard
      (hIndPair i) (hIndPair j) (hCd i j hij) (hCd i k hik) (hCd j k hjk)
      hCall hPC hQC hDC hlinkT

end PaperFour.DenseSpareWitnessClose

#print axioms PaperFour.DenseSpareWitnessClose.dense_spare_witness_close
