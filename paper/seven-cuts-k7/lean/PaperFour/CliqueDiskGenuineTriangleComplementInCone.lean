import PaperFour.SideBoundary
import PaperFour.SideConnected

namespace PaperFour.CliqueDiskGenuineTriangleComplementInCone
open C21 C21.Graph Finset
open scoped Classical
private theorem disk_boundary_membership (G : Graph) (A : Finset (Fin G.n))
    (v : Fin G.n) :
    v ∈ G.boundary A ↔ v ∉ A ∧ ∃ a ∈ A, G.graph.Adj a v := by
  classical
  have hs (x y : Fin G.n) (h : G.graph.Adj x y) : G.graph.Adj y x := h.symm
  first
  | exact G.mem_boundary A v
  | exact C21.Graph.mem_boundary
  | change v ∈ vertexBoundary G.graph A ↔ _
    exact mem_vertexBoundary G.graph A v
  | simp [C21.Graph.boundary, C21.Graph.neighbours] at hs ⊢ <;> aesop
    done
  | simp [C21.Graph.boundary, C21.Graph.neighbours] at hs ⊢ <;> grind
    done
  | exact?

private theorem disk_paths_of_small_boundary {α : Type*}
    (G : Graph) (E B S : Finset (Fin G.n)) (hk : KConnected 7 G)
    (hsep : G.Separated E B) (hB : B.Nonempty) (hS : S.card < 7)
    (J : SimpleGraph α) (P : α → Prop) (f : Fin G.n → α)
    (hf : Function.Injective f) (r : α)
    (hbad : ∀ u, P u → ¬ Within J P r u → ∃ d ∈ E, f d = u)
    (hstep : ∀ d ∈ E, P (f d) → ¬ Within J P r (f d) →
      ∀ e, G.graph.Adj d e → e ∉ S → P (f e) ∧ J.Adj (f d) (f e)) :
    ∀ u, P u → ∀ v, P v → Within J P u v := by
  classical
  let A : Finset (Fin G.n) := univ.filter (fun d => P (f d) ∧ ¬ Within J P r (f d))
  have hm (d : Fin G.n) : d ∈ A ↔ P (f d) ∧ ¬ Within J P r (f d) := by
    simp [A]
  have hAE : A ⊆ E := by
    intro d hd
    obtain ⟨e, he, hed⟩ := hbad (f d) ((hm d).1 hd).1 ((hm d).1 hd).2
    rwa [hf hed] at he
  have hAB : G.Separated A B := by
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro d hd hb
      exact (Finset.disjoint_left.mp hsep.1) (hAE hd) hb
    · intro d hd e he
      exact hsep.2 d (hAE hd) e he
  have hAS : G.boundary A ⊆ S := by
    intro e he
    obtain ⟨heA, d, hd, hde⟩ := (disk_boundary_membership G A e).1 he
    by_contra heS
    obtain ⟨hdP, hdBad⟩ := (hm d).1 hd
    obtain ⟨heP, hdeJ⟩ := hstep d (hAE hd) hdP hdBad e hde heS
    exact heA ((hm e).2 ⟨heP, fun p => hdBad (Within.step p hdeJ.symm hdP)⟩)
  have hreach (u : α) (hu : P u) : Within J P r u := by
    by_contra hru
    obtain ⟨d, _, hdu⟩ := hbad u hu hru
    have hd : d ∈ A := (hm d).2 (by rw [hdu]; exact ⟨hu, hru⟩)
    have hlo := hk.2 A B ⟨d, hd⟩ hB hAB
    have hhi := Finset.card_le_card hAS
    omega
  intro u hu v hv
  exact (hreach u hu).reverse.trans (hreach v hv)
theorem clique_disk_genuine_triangle_complement_in_cone : ∀ (G : Graph) (E B W F L : Finset (Fin G.n)) (a b c : Fin G.n), KConnected 7 G → G.Separated E B → B.Nonempty → [a,b,c].Nodup → let C : Finset (Fin G.n) := {a,b,c}; let U := E ∪ C; Disjoint E C → Disjoint W C → G.boundary E = W ∪ C → W.card = 4 → F ⊆ W → F.card = 2 → L ⊆ E → ¬ G.graph.Adj a b → (∀ x ∈ E, ∀ y ∈ F, G.graph.Adj x y → x ∈ L) → let J : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun u v => u ∈ U ∧ v ∈ U ∧ (((u ∈ E ∨ v ∈ E) ∧ G.graph.Adj u v) ∨ (u ∈ C ∧ v ∈ C ∧ u ≠ v))); let V := insert none (U.image some); let H : SimpleGraph (Option (Fin G.n)) := SimpleGraph.fromRel (fun u v => (∃ x y, u = some x ∧ v = some y ∧ J.Adj x y) ∨ (u = none ∧ ∃ x ∈ insert a (insert b L), v = some x)); (∀ R : Finset (Fin G.n), R ⊆ U → R.card ≤ 2 → ∀ u ∈ U \ R, ∀ v ∈ U \ R, Within J (fun w => w ∈ U \ R) u v) ∧ (∀ z ∈ E \ L, ∀ x ∈ U, ∀ y ∈ U, G.graph.Adj z x → G.graph.Adj z y → G.graph.Adj x y → let Q : Finset (Option (Fin G.n)) := {some z,some x,some y}; ∀ u ∈ V \ Q, ∀ v ∈ V \ Q, Within H (fun w => w ∈ V \ Q) u v) := by
  classical
  intro G E B W F L a b c hk hsep hB hn C U _ _ hboundary hW hFW hF hLE hab hLF J V H
  have hEU {d : Fin G.n} (hd : d ∈ E) : d ∈ U := Finset.mem_union.mpr (Or.inl hd)
  have hCU {d : Fin G.n} (hd : d ∈ C) : d ∈ U := Finset.mem_union.mpr (Or.inr hd)
  have hab' : a ≠ b := by
    intro h
    subst b
    simp at hn
  have hcardC : C.card = 3 := by
    first
    | simpa [C] using List.toFinset_card_of_nodup hn
    | have hac' : a ≠ c := by
        intro h
        subst c
        simp at hn
      have hbc' : b ≠ c := by
        intro h
        subst c
        simp at hn
      simp [C, Finset.card_insert_of_notMem, hab', hac', hbc']
  have hj {d e : Fin G.n} (hd : d ∈ E) (he : e ∈ U) (hde : G.graph.Adj d e) :
      J.Adj d e :=
    ⟨hde.ne, Or.inl ⟨hEU hd, he, Or.inl ⟨Or.inl hd, hde⟩⟩⟩
  have hjC {d e : Fin G.n} (hd : d ∈ C) (he : e ∈ C) (hne : d ≠ e) :
      J.Adj d e :=
    ⟨hne, Or.inl ⟨hCU hd, hCU he, Or.inr ⟨hd, he, hne⟩⟩⟩
  have hWout {d e : Fin G.n} (hd : d ∈ E) (he : e ∉ U) (hde : G.graph.Adj d e) :
      e ∈ W := by
    have hm := (disk_boundary_membership G E e).2
      ⟨fun h => he (hEU h), d, hd, hde⟩
    rw [hboundary] at hm
    exact (Finset.mem_union.mp hm).resolve_right (fun h => he (hCU h))
  constructor
  · intro R _ hR
    have hsurv : (C \ R).Nonempty := by
      by_contra hnR
      have hCR : C ⊆ R := by
        intro d hd
        by_contra hdR
        exact hnR ⟨d, Finset.mem_sdiff.mpr ⟨hd, hdR⟩⟩
      have hle := Finset.card_le_card hCR
      omega
    obtain ⟨r, hr⟩ := hsurv
    obtain ⟨hrC, hrR⟩ := Finset.mem_sdiff.mp hr
    have hrP : r ∈ U \ R := Finset.mem_sdiff.mpr ⟨hCU hrC, hrR⟩
    have hs : (W ∪ R).card < 7 := by
      have hle : (W ∪ R).card ≤ W.card + R.card := Finset.card_union_le _ _
      omega
    refine disk_paths_of_small_boundary G E B (W ∪ R) hk hsep hB hs J
      (fun d => d ∈ U \ R) id (by intro d e h; exact h) r ?_ ?_
    · intro d hd hbad
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hd).1 with hdE | hdC
      · exact ⟨d, hdE, rfl⟩
      · exfalso
        apply hbad
        change Within J (fun w => w ∈ U \ R) r d
        by_cases h : r = d
        · rw [← h]
          exact Within.refl hrP
        · exact Within.step (Within.refl hrP) (hjC hrC hdC h) hd
    · intro d hd _ _ e hde heS
      have heU : e ∈ U := by
        by_contra he
        exact heS (Finset.mem_union.mpr (Or.inl (hWout hd he hde)))
      have heR : e ∉ R := fun he => heS (Finset.mem_union.mpr (Or.inr he))
      exact ⟨Finset.mem_sdiff.mpr ⟨heU, heR⟩, hj hd heU hde⟩
  · intro z _ x _ y _ hzx hzy hxy Q
    let T : Finset (Fin G.n) := {z,x,y}
    let P : Option (Fin G.n) → Prop := fun w => w ∈ V \ Q
    have hnP : P none := by simp [P, V, Q]
    have hsome (d : Fin G.n) : P (some d) ↔ d ∈ U ∧ d ∉ T := by
      have hV : some d ∈ V ↔ d ∈ U := by
        change some d ∈ insert none (U.image some) ↔ _
        simp only [Finset.mem_insert, Option.some_ne_none, false_or]
        constructor
        · intro hd
          obtain ⟨e, he, hed⟩ := Finset.mem_image.mp hd
          rwa [Option.some.inj hed] at he
        · intro hd
          exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
      have hQ : some d ∈ Q ↔ d ∈ T := by simp [Q, T]
      change some d ∈ V \ Q ↔ _
      rw [Finset.mem_sdiff, hV, hQ]
    have hh {d e : Fin G.n} (h : J.Adj d e) : H.Adj (some d) (some e) :=
      ⟨fun he => h.ne (Option.some.inj he), Or.inl (Or.inl ⟨d, e, rfl, rfl, h⟩)⟩
    have hapex (d : Fin G.n) (hd : d ∈ insert a (insert b L)) (hp : P (some d)) :
        Within H P none (some d) := by
      apply Within.step (Within.refl hnP) _ hp
      exact ⟨by simp, Or.inl (Or.inr ⟨rfl, d, hd, rfl⟩)⟩
    have htri (d e : Fin G.n) (hd : d ∈ T) (he : e ∈ T) (hne : d ≠ e) :
        G.graph.Adj d e := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hd he
      rcases hd with hd | hd | hd <;> rcases he with he | he | he <;>
        rw [hd, he] at hne ⊢ <;>
        first
        | exact (hne rfl).elim
        | exact hzx
        | exact hzy
        | exact hxy
        | exact hzx.symm
        | exact hzy.symm
        | exact hxy.symm
    have hsurv : ∃ r : Fin G.n, (r = a ∨ r = b) ∧ r ∉ T := by
      by_cases ha : a ∈ T
      · exact ⟨b, Or.inr rfl, fun hb => hab (htri a b ha hb hab')⟩
      · exact ⟨a, Or.inl rfl, ha⟩
    obtain ⟨r, hrab, hrT⟩ := hsurv
    have hrC : r ∈ C := by rcases hrab with h | h <;> simp [C, h]
    have hrA : r ∈ insert a (insert b L) := by rcases hrab with h | h <;> simp [h]
    have hreachR : Within H P none (some r) :=
      hapex r hrA ((hsome r).2 ⟨hCU hrC, hrT⟩)
    have hreachC (d : Fin G.n) (hd : d ∈ C) (hp : P (some d)) :
        Within H P none (some d) := by
      by_cases h : r = d
      · rwa [← h]
      · exact Within.step hreachR (hh (hjC hrC hd h)) hp
    have ht : T.card ≤ 3 := by
      calc
        T.card ≤ (insert x ({y} : Finset (Fin G.n))).card + 1 := by
          change (insert z (insert x ({y} : Finset (Fin G.n)))).card ≤ _
          apply Finset.card_insert_le
        _ ≤ ({y} : Finset (Fin G.n)).card + 1 + 1 := by
          apply Nat.add_le_add_right
          apply Finset.card_insert_le
        _ = 3 := by simp
    have hwf : (W \ F).card = W.card - F.card := Finset.card_sdiff_of_subset hFW
    have hs : (T ∪ (W \ F)).card < 7 := by
      have hle : (T ∪ (W \ F)).card ≤ T.card + (W \ F).card :=
        Finset.card_union_le _ _
      omega
    refine disk_paths_of_small_boundary G E B (T ∪ (W \ F)) hk hsep hB hs H
      P some (by intro d e h; exact Option.some.inj h) none ?_ ?_
    · intro u hu hbad
      cases u with
      | none => exact (hbad (Within.refl hnP)).elim
      | some d =>
        rcases Finset.mem_union.mp ((hsome d).1 hu).1 with hdE | hdC
        · exact ⟨d, hdE, rfl⟩
        · exact (hbad (hreachC d hdC hu)).elim
    · intro d hd hdP hbad e hde heS
      have heT : e ∉ T := fun he => heS (Finset.mem_union.mpr (Or.inl he))
      have heU : e ∈ U := by
        by_contra he
        have heW := hWout hd he hde
        have heF : e ∈ F := by
          by_contra heF
          exact heS (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨heW, heF⟩)))
        have hdL := hLF d hd e heF hde
        have hdA : d ∈ insert a (insert b L) :=
          Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hdL)))
        exact hbad (hapex d hdA hdP)
      exact ⟨(hsome e).2 ⟨heU, heT⟩, hh (hj hd heU hde)⟩

end PaperFour.CliqueDiskGenuineTriangleComplementInCone

#print axioms PaperFour.CliqueDiskGenuineTriangleComplementInCone.clique_disk_genuine_triangle_complement_in_cone
