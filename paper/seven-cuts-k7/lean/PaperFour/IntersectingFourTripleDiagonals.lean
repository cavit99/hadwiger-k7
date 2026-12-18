import PaperFour.Glue
import PaperFour.TriangleFreeFour

namespace PaperFour.IntersectingFourTripleDiagonals
open C21 C21.Graph Finset
open scoped Classical
theorem intersecting_four_triple_diagonals : ∀ (G : Graph) (T : Finset (Fin G.n)) (E : Fin 2 → Finset (Fin G.n)) (r a b : Fin G.n) (u v : Fin 2 → Fin G.n), let U := fun i j : Fin 2 => ({r,u i,v j} : Finset (Fin G.n)); let P := fun i j : Fin 2 => ({u (i+1),v (j+1)} : Finset (Fin G.n)); let stable := fun X : Finset (Fin G.n) => G.graph.IsIndepSet (↑X : Set (Fin G.n)); let bip := fun X : Finset (Fin G.n) => ∃ f : Fin G.n → Bool, ∀ x ∈ X, ∀ y ∈ X, G.graph.Adj x y → f x ≠ f y; let own := fun (s : Fin 2) (X Y : Finset (Fin G.n)) => ∃ f : Fin G.n → Fin 6, (∀ x ∈ E s ∪ T, ∀ y ∈ E s ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ x = y ∨ (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)); SevenColour.CriticalAt 6 G → G.Separated (E 0) (E 1) → (∀ x, x ∈ T ↔ x ∉ E 0 ∧ x ∉ E 1) → [r,u 0,u 1,v 0,v 1,a,b].Nodup → T = {r,u 0,u 1,v 0,v 1,a,b} → (∀ i j, stable (U i j) ∧ stable (P i j) ∧ bip (T \ U i j)) → (∀ (s : Fin 2) (D : Finset (Fin G.n)), D ⊆ T → D.card = 3 → bip (T \ D) → ∃ tag : Fin G.n → Bool, ∀ X Y : Finset (Fin G.n), X ⊆ T → Y ⊆ T → X.card = 3 → Y.card = 2 → Disjoint X Y → stable X → stable Y → (∃ e : Bool, (∀ x ∈ X \ D, tag x = e) ∧ (∀ y ∈ Y \ D, tag y = !e)) → own s X Y) → (∃ s : Fin 2, ∀ i j, (own s (U i j) (P i j) ↔ i = j) ∧ (own (s+1) (U i j) (P i j) ↔ i ≠ j)) ∧ G.graph.Adj r a ∧ G.graph.Adj r b ∧ G.graph.Adj a b := by
  intro G T E r a b u v U P stable bip own hc hsep hT hn hset hbase hframe
  have hnc : ¬ G.graph.Colorable 6 := hc.1
  have h01 : (0 : Fin 2) + 1 = 1 := by decide
  have h11 : (1 : Fin 2) + 1 = 0 := by decide
  have hneq : (0 : Fin 2) ≠ 1 := by decide
  have htwo : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have boolOpp (p q : Bool) (h : p ≠ q) : q = !p := by
    cases p <;> cases q
    · exact False.elim (h rfl)
    · rfl
    · rfl
    · exact False.elim (h rfl)
  have boolInv (p : Bool) : Bool.not (Bool.not p) = p := by
    cases p <;> rfl
  have hN :
      (r ≠ u 0 ∧ r ≠ u 1 ∧ r ≠ v 0 ∧ r ≠ v 1 ∧ r ≠ a ∧ r ≠ b) ∧
      (u 0 ≠ u 1 ∧ u 0 ≠ v 0 ∧ u 0 ≠ v 1 ∧ u 0 ≠ a ∧ u 0 ≠ b) ∧
      (u 1 ≠ v 0 ∧ u 1 ≠ v 1 ∧ u 1 ≠ a ∧ u 1 ≠ b) ∧
      (v 0 ≠ v 1 ∧ v 0 ≠ a ∧ v 0 ≠ b) ∧ (v 1 ≠ a ∧ v 1 ≠ b) ∧ a ≠ b := by
    simpa [List.nodup_cons, not_or] using hn
  rcases hN with ⟨⟨hru0,hru1,hrv0,hrv1,hra,hrb⟩,
    ⟨hu01,hu0v0,hu0v1,hu0a,hu0b⟩, ⟨hu1v0,hu1v1,hu1a,hu1b⟩,
    ⟨hv01,hv0a,hv0b⟩, ⟨hv1a,hv1b⟩, hab⟩
  have hdata : ∀ i j, U i j ⊆ T ∧ P i j ⊆ T ∧
      (U i j).card = 3 ∧ (P i j).card = 2 ∧ Disjoint (U i j) (P i j) := by
    intro i j
    rcases htwo i with hi | hi <;> rcases htwo j with hj | hj <;>
      subst i <;> subst j <;>
      simp [U, P, h01, h11, hset, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, Finset.card_insert_of_notMem,
        Finset.disjoint_left, or_imp, forall_and, hru0, hru1, hrv0, hrv1,
        hu01, hu01.symm, hu0v0, hu0v1, hu1v0, hu1v1, hu0v0.symm, hu0v1.symm,
        hu1v0.symm, hu1v1.symm, hv01, hv01.symm]
  have request (s : Fin 2) (D : Finset (Fin G.n)) (hD : D ⊆ T)
      (hcD : D.card = 3) (hbD : bip (T \ D)) :
      ∃ tag : Fin G.n → Bool, ∀ i j,
        (∃ e : Bool, (∀ x ∈ U i j \ D, tag x = e) ∧
          (∀ y ∈ P i j \ D, tag y = !e)) → own s (U i j) (P i j) := by
    obtain ⟨tag, ht⟩ := hframe s D hD hcD hbD
    refine ⟨tag, ?_⟩
    intro i j he
    obtain ⟨hX,hY,hcX,hcY,hXY⟩ := hdata i j
    exact ht _ _ hX hY hcX hcY hXY (hbase i j).1 (hbase i j).2.1 he
  have exclusive (i j : Fin 2) :
      ¬ (own 0 (U i j) (P i j) ∧ own 1 (U i j) (P i j)) := by
    rintro ⟨⟨f,hf,hfT⟩,⟨g,hg,hgT⟩⟩
    apply hnc
    have left (x : Fin G.n) (hx : x ∉ E 1) : x ∈ E 0 ∪ T := by
      by_cases hx0 : x ∈ E 0
      · exact Finset.mem_union.mpr (Or.inl hx0)
      · exact Finset.mem_union.mpr (Or.inr ((hT x).mpr ⟨hx0,hx⟩))
    have right (x : Fin G.n) (hx : x ∉ E 0) : x ∈ E 1 ∪ T := by
      by_cases hx1 : x ∈ E 1
      · exact Finset.mem_union.mpr (Or.inl hx1)
      · exact Finset.mem_union.mpr (Or.inr ((hT x).mpr ⟨hx,hx1⟩))
    refine PaperFour.Glue.partition_glue G 6 (E 0) (E 1) f g hsep ?_ ?_ ?_
    · intro x hx y hy e
      exact hf x (left x hx) y (left y hy) e
    · intro x hx y hy e
      exact hg x (right x hx) y (right y hy) e
    · intro x hx0 hx1 y hy0 hy1
      have hx := (hT x).mpr ⟨hx0,hx1⟩
      have hy := (hT y).mpr ⟨hy0,hy1⟩
      exact (hfT x hx y hy).trans (hgT x hx y hy).symm
  let diag := fun s : Fin 2 => own s (U 0 0) (P 0 0) ∧ own s (U 1 1) (P 1 1)
  let off := fun s : Fin 2 => own s (U 0 1) (P 0 1) ∧ own s (U 1 0) (P 1 0)
  have chooseDiag (s : Fin 2) : diag s ∨ off s := by
    obtain ⟨tag, ht⟩ := request s (U 0 0) (hdata 0 0).1
      (hdata 0 0).2.2.1 (hbase 0 0).2.2
    by_cases he : tag (u 1) = tag (v 1)
    · left
      refine ⟨ht 0 0 ⟨!(tag (u 1)), ?_, ?_⟩, ht 1 1 ⟨tag (u 1), ?_, ?_⟩⟩
      · intro x hx
        obtain ⟨hx, hdx⟩ := Finset.mem_sdiff.mp hx
        exact False.elim (hdx hx)
      · intro y hy
        obtain ⟨hy, _⟩ := Finset.mem_sdiff.mp hy
        simp only [P, h01, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact (boolInv (tag (u 1))).symm
        · exact he.symm.trans (boolInv (tag (u 1))).symm
      · intro x hx
        obtain ⟨hx, hdx⟩ := Finset.mem_sdiff.mp hx
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact False.elim (hdx (by simp [U]))
        · rfl
        · exact he.symm
      · intro y hy
        obtain ⟨hy, hdy⟩ := Finset.mem_sdiff.mp hy
        simp only [P, h11, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact False.elim (hdy (by simp [U]))
        · exact False.elim (hdy (by simp [U]))
    · have hop := boolOpp (tag (u 1)) (tag (v 1)) he
      right
      refine ⟨ht 0 1 ⟨!(tag (u 1)), ?_, ?_⟩, ht 1 0 ⟨tag (u 1), ?_, ?_⟩⟩
      · intro x hx
        obtain ⟨hx, hdx⟩ := Finset.mem_sdiff.mp hx
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact False.elim (hdx (by simp [U]))
        · exact False.elim (hdx (by simp [U]))
        · exact hop
      · intro y hy
        obtain ⟨hy, hdy⟩ := Finset.mem_sdiff.mp hy
        simp only [P, h01, h11, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact (boolInv (tag (u 1))).symm
        · exact False.elim (hdy (by simp [U]))
      · intro x hx
        obtain ⟨hx, hdx⟩ := Finset.mem_sdiff.mp hx
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact False.elim (hdx (by simp [U]))
        · rfl
        · exact False.elim (hdx (by simp [U]))
      · intro y hy
        obtain ⟨hy, hdy⟩ := Finset.mem_sdiff.mp hy
        simp only [P, h01, h11, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact False.elim (hdy (by simp [U]))
        · exact hop
  have pick : ∃ s, diag s ∧ off (s+1) := by
    rcases chooseDiag 0 with h0 | h0 <;> rcases chooseDiag 1 with h1 | h1
    · exact False.elim (exclusive 0 0 ⟨h0.1,h1.1⟩)
    · exact ⟨0,h0,by simpa only [h01] using h1⟩
    · exact ⟨1,h1,by simpa only [h11] using h0⟩
    · exact False.elim (exclusive 0 1 ⟨h0.1,h1.1⟩)
  obtain ⟨s, hd, ho⟩ := pick
  have noBoth (i j : Fin 2) :
      ¬ (own s (U i j) (P i j) ∧ own (s+1) (U i j) (P i j)) := by
    rcases htwo s with hs | hs
    · rw [hs, h01]
      exact exclusive i j
    · rw [hs, h11]
      exact fun h => exclusive i j ⟨h.2,h.1⟩
  have nd00 : ¬ own (s+1) (U 0 0) (P 0 0) := fun h => noBoth 0 0 ⟨hd.1,h⟩
  have nd11 : ¬ own (s+1) (U 1 1) (P 1 1) := fun h => noBoth 1 1 ⟨hd.2,h⟩
  have no01 : ¬ own s (U 0 1) (P 0 1) := fun h => noBoth 0 1 ⟨h,ho.1⟩
  have no10 : ¬ own s (U 1 0) (P 1 0) := fun h => noBoth 1 0 ⟨h,ho.2⟩
  refine ⟨⟨s, ?_⟩, ?_⟩
  · intro i j
    rcases htwo i with hi | hi <;> rcases htwo j with hj | hj <;>
      subst i <;> subst j <;>
      simp [hd.1, hd.2, ho.1, ho.2, nd00, nd11, no01, no10, hneq, Ne.symm hneq]
  · by_contra hbad
    let D : Finset (Fin G.n) := {u 0,u 1,v 0}
    let W : Finset (Fin G.n) := {r,v 1,a,b}
    have hD : D ⊆ T := by
      simp [D, hset, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    have hcD : D.card = 3 := by
      simp [D, Finset.card_insert_of_notMem, hu01, hu0v0, hu1v0]
    have hW : T \ D = W := by
      ext x
      simp only [hset, D, W, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx,hxD⟩
        rcases hx with hx | hx | hx | hx | hx | hx | hx
        · exact Or.inl hx
        · exact False.elim (hxD (Or.inl hx))
        · exact False.elim (hxD (Or.inr (Or.inl hx)))
        · exact False.elim (hxD (Or.inr (Or.inr hx)))
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr (Or.inl hx))
        · exact Or.inr (Or.inr (Or.inr hx))
      · intro hx
        rcases hx with hx | hx | hx | hx <;> subst x <;>
          simp [hru0, hru1, hrv0, hu0v1.symm, hu1v1.symm, hv01.symm,
            hu0a.symm, hu1a.symm, hv0a.symm, hu0b.symm, hu1b.symm, hv0b.symm]
    have hcW : W.card = 4 := by
      simp [W, Finset.card_insert_of_notMem, hrv1, hra, hrb, hv1a, hv1b, hab]
    have hrv : ¬ G.graph.Adj r (v 1) := by
      have hind := (hbase 0 1).1
      exact hind (by simp [U] : r ∈ (↑(U 0 1) : Set (Fin G.n)))
        (by simp [U] : v 1 ∈ (↑(U 0 1) : Set (Fin G.n))) hrv1
    obtain ⟨f,hf⟩ := (hbase 0 0).2.2
    have hv : v 1 ∈ T \ U 0 0 := by
      simp [hset, U, hrv1.symm, hu0v1.symm, hv01.symm]
    have ha : a ∈ T \ U 0 0 := by
      simp [hset, U, hra.symm, hu0a.symm, hv0a.symm]
    have hb : b ∈ T \ U 0 0 := by
      simp [hset, U, hrb.symm, hu0b.symm, hv0b.symm]
    have hvab : ¬ (G.graph.Adj (v 1) a ∧ G.graph.Adj a b ∧ G.graph.Adj b (v 1)) := by
      rintro ⟨eva,eab,ebv⟩
      have h₁ := hf (v 1) hv a ha eva
      have h₂ := hf a ha b hb eab
      have h₃ := hf b hb (v 1) hv ebv
      cases hfv : f (v 1) <;> cases hfa : f a <;> cases hfb : f b <;>
        simp [hfv, hfa, hfb] at h₁ h₂ h₃
    have edgeNe {x y : Fin G.n} (e : G.graph.Adj x y) : x ≠ y :=
      G.graph.ne_of_adj e
    have htri : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W,
        G.graph.Adj x y → G.graph.Adj y z → ¬ G.graph.Adj z x := by
      intro x hx y hy z hz ex ey ez
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      rcases hx with hx | hx | hx | hx <;>
        rcases hy with hy | hy | hy | hy <;>
        rcases hz with hz | hz | hz | hz <;>
        subst x <;> subst y <;> subst z <;>
        first
        | exact edgeNe ex rfl
        | exact edgeNe ey rfl
        | exact edgeNe ez rfl
        | exact hrv ex
        | exact hrv ex.symm
        | exact hrv ey
        | exact hrv ey.symm
        | exact hrv ez
        | exact hrv ez.symm
        | refine hbad ⟨?_, ?_, ?_⟩ <;>
            first | exact ex | exact ey | exact ez | exact ex.symm | exact ey.symm | exact ez.symm
        | refine hvab ⟨?_, ?_, ?_⟩ <;>
            first | exact ex | exact ey | exact ez | exact ex.symm | exact ey.symm | exact ez.symm
    obtain ⟨L,R,hLR,_,hL,hR⟩ := PaperFour.TriangleFreeFour.four_bipartite G W hcW htri
    have hbD : bip (T \ D) := by
      rw [hW]
      refine ⟨fun x => if x ∈ L then true else false, ?_⟩
      intro x hx y hy e
      rw [← hLR] at hx hy
      by_cases hxl : x ∈ L <;> by_cases hyl : y ∈ L
      · exact False.elim (hL hxl hyl (edgeNe e) e)
      · simp [hxl, hyl]
      · simp [hxl, hyl]
      · have hxr := (Finset.mem_union.mp hx).resolve_left hxl
        have hyr := (Finset.mem_union.mp hy).resolve_left hyl
        exact False.elim (hR hxr hyr (edgeNe e) e)
    obtain ⟨tag, ht⟩ := request s D hD hcD hbD
    by_cases he : tag r = tag (v 1)
    · refine no01 (ht 0 1 ⟨tag r, ?_, ?_⟩)
      · intro x hx
        obtain ⟨hx, hdx⟩ := Finset.mem_sdiff.mp hx
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rfl
        · exact False.elim (hdx (by simp [D]))
        · exact he.symm
      · intro y hy
        obtain ⟨hy, hdy⟩ := Finset.mem_sdiff.mp hy
        simp only [P, h01, h11, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact False.elim (hdy (by simp [D]))
        · exact False.elim (hdy (by simp [D]))
    · have hop := boolOpp (tag r) (tag (v 1)) he
      refine no10 (ht 1 0 ⟨tag r, ?_, ?_⟩)
      · intro x hx
        obtain ⟨hx, hdx⟩ := Finset.mem_sdiff.mp hx
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · rfl
        · exact False.elim (hdx (by simp [D]))
        · exact False.elim (hdx (by simp [D]))
      · intro y hy
        obtain ⟨hy, hdy⟩ := Finset.mem_sdiff.mp hy
        simp only [P, h01, h11, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact False.elim (hdy (by simp [D]))
        · exact hop

end PaperFour.IntersectingFourTripleDiagonals

#print axioms PaperFour.IntersectingFourTripleDiagonals.intersecting_four_triple_diagonals
