import PaperFour.DiskExclusion
import PaperFour.CriticalSixThreePinDiskBlockFromOwnedBipartition

namespace PaperFour.CriticalSixTwoSetsExcludeThreePinDiskFromWeb
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_two_sets_exclude_three_pin_disk_from_web : ∀ (G : Graph) (E W : Finset (Fin G.n)) (p : Fin G.n → Bool), SevenColour.CriticalAt 6 G → KConnected 7 G → 3 ≤ E.card → (∀ x ∈ E, ∀ y ∈ E, Within G.graph (fun z => z ∈ E) x y) → let T := G.boundary E; let D := T \ W; let d := fun x => (E ∩ G.neighbours x).card; let m := ∑ x ∈ E, d x; T.card = 7 → W ⊆ T → W.card = 4 → (∀ x ∈ W, ∀ y ∈ W, G.graph.Adj x y → p x ≠ p y) → m + 2 * (∑ x ∈ D, d x) ≤ 6 * E.card → (∀ (P Q : Finset (Fin G.n)), P ∪ Q = W → Disjoint P Q → P.card = 2 → Q.card = 2 → G.graph.IsIndepSet (↑P : Set (Fin G.n)) → G.graph.IsIndepSet (↑Q : Set (Fin G.n)) → ¬ (∃ X Y : Finset (Fin G.n), X ⊆ E ∪ T ∧ Y ⊆ E ∪ T ∧ Disjoint X Y ∧ X ∩ T = P ∧ Y ∩ T = Q ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z, ∀ y ∈ Z, Within G.graph (fun z => z ∈ Z) x y)) → m + 2 * (∑ x ∈ W, d x) ≤ 6 * E.card + 2) → (∀ (S : Finset (Fin G.n)) (K : Finset (Fin 6)) (g : Fin G.n → Fin 6), S ⊆ D → K.card = 4 → (∀ s ∈ S, g s ∈ K) → (∀ x ∈ S, ∀ y ∈ S, G.graph.Adj x y → g x ≠ g y) → ∃ h : Fin G.n → Fin 6, (∀ x ∈ E, h x ∈ K) ∧ (∀ x ∈ E, ∀ y ∈ E, G.graph.Adj x y → h x ≠ h y) ∧ (∀ x ∈ E, ∀ y ∈ S, G.graph.Adj x y → h x ≠ g y)) → False := by
  classical
  intro G E W p hcrit hconn hE hEC T D d m hT hWT hW hp hD hweb hext
  have hc := (C21.Graph.critical_iff_paper2 G).mp ((SevenColour.six_critical G).mp hcrit)
  have hboundary (v : Fin G.n) :
      v ∈ T ↔ v ∉ E ∧ ∃ u ∈ E, G.graph.Adj u v := by
    change v ∈ G.boundary E ↔ _
    have hsym : (∃ u ∈ E, G.graph.Adj v u) ↔ (∃ u ∈ E, G.graph.Adj u v) := by
      constructor <;> rintro ⟨u, hu, e⟩ <;> exact ⟨u, hu, e.symm⟩
    first
    | exact C21.mem_vertexBoundary G.graph E v
    | exact mem_vertexBoundary G.graph E v
    | exact?
    | simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
        Finset.Nonempty, and_comm] <;> done
    | rw [← hsym]
      simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
        Finset.Nonempty, and_comm]
  have hnotEuler : ¬ m + 2 * (∑ x ∈ W, d x) ≤ 6 * E.card + 2 := by
    intro hEuler
    exact PaperFour.DiskExclusion.disk_exclusion G E W hconn hE hT hWT hW
      (fun _ _ => True) (fun _ => hD) (fun _ => hEuler) trivial trivial
  have useBags (P Q A B : Finset (Fin G.n)) (hPQ : P ∪ Q = W)
      (hP : 1 < P.card)
      (hiP : G.graph.IsIndepSet (↑P : Set (Fin G.n)))
      (hiQ : G.graph.IsIndepSet (↑Q : Set (Fin G.n)))
      (hA : A ⊆ E ∪ T) (hB : B ⊆ E ∪ T) (hAB : Disjoint A B)
      (hAT : A ∩ T = P) (hBT : B ∩ T = Q)
      (hAc : ∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y)
      (hBc : ∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) :
      False := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
    have hb' : ∃ b ∈ P, a ≠ b := by
      by_contra hn
      have hsub : P ⊆ ({a} : Finset (Fin G.n)) := by
        intro x hx
        have he : a = x := by
          by_contra hne
          exact hn ⟨x, hx, hne⟩
        simp [← he]
      have hh := Finset.card_le_card hsub
      simp at hh
      omega
    obtain ⟨b, hb, hab⟩ := hb'
    have haA : a ∈ A := (Finset.mem_inter.mp (hAT.symm ▸ ha)).1
    have hbA : b ∈ A := (Finset.mem_inter.mp (hAT.symm ▸ hb)).1
    let C : Set (Fin G.n) := ↑A
    let X : Set (Fin G.n) := ↑(A ∪ B)
    let Y : Set (Fin G.n) := {x | x ∉ E}
    have hCX : C ⊆ X := fun x hx => Finset.mem_union.mpr (Or.inl hx)
    have htoB {x : Fin G.n} (hx : x ∈ X \ C) : x ∈ B :=
      (Finset.mem_union.mp hx.1).resolve_left hx.2
    have hfromB {x : Fin G.n} (hx : x ∈ B) : x ∈ X \ C :=
      ⟨Finset.mem_union.mpr (Or.inr hx), fun ha' => Finset.disjoint_left.mp hAB ha' hx⟩
    have hAP {x : Fin G.n} (hx : x ∈ A) (hn : x ∉ E) : x ∈ P := by
      rw [← hAT]
      exact Finset.mem_inter.mpr ⟨hx, (Finset.mem_union.mp (hA hx)).resolve_left hn⟩
    have hBQ {x : Fin G.n} (hx : x ∈ B) (hn : x ∉ E) : x ∈ Q := by
      rw [← hBT]
      exact Finset.mem_inter.mpr ⟨hx, (Finset.mem_union.mp (hB hx)).resolve_left hn⟩
    have hiA : G.graph.IsIndepSet (Y ∩ C) := by
      intro u hu v hv hne
      exact hiP (hAP hu.2 hu.1) (hAP hv.2 hv.1) hne
    have hiB : G.graph.IsIndepSet (Y ∩ (X \ C)) := by
      intro u hu v hv hne
      exact hiQ (hBQ (htoB hu.2) hu.1) (hBQ (htoB hv.2) hv.1) hne
    have hedge (s t : C) (e : G.graph.Adj s.val t.val) :
        (SimpleGraph.induce C G.graph).Reachable s t := by
      have e' : (SimpleGraph.induce C G.graph).Adj s t := by
        change G.graph.Adj s.val t.val
        exact e
      exact ⟨.cons e' .nil⟩
    have hlift {u v : Fin G.n} (q : Within G.graph (fun z => z ∈ A) u v) :
        ∀ (hu : u ∈ A) (hv : v ∈ A),
          (SimpleGraph.induce C G.graph).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      induction q with
      | refl hz =>
          intro hu hv
          exact ⟨.nil⟩
      | step q adj hz ih =>
          intro hu hv
          exact (ih hu q.finish).trans (hedge ⟨_, q.finish⟩ ⟨_, hv⟩ adj)
    have hpre : (SimpleGraph.induce C G.graph).Preconnected := by
      intro u v
      exact hlift (hAc u.val u.property v.val v.property) u.property v.property
    have hneC : Nonempty C := ⟨⟨a, haA⟩⟩
    have hC : (SimpleGraph.induce C G.graph).Connected := by
      first
      | exact ⟨hpre, hneC⟩
      | exact ⟨hneC, hpre⟩
      | exact ⟨(⟨a, haA⟩ : C), hpre ⟨a, haA⟩⟩
      | exact?
    obtain ⟨c, hcA, hcB, _, hcY⟩ :=
      Paper2.ExtMader.sixColourable_after_component_contractions hc
        hCX hC haA hbA hab hiA hiB
    have hconstB {u v : Fin G.n} (q : Within G.graph (fun z => z ∈ B) u v) :
        c u = c v := by
      induction q with
      | refl => rfl
      | step q adj hz ih =>
          exact ih.trans (hcB _ (hfromB q.finish) _ (hfromB hz) adj)
    obtain ⟨k, hk⟩ : ∃ k : Fin 6, ∀ x ∈ B, c x = k := by
      by_cases h : B.Nonempty
      · obtain ⟨v, hv⟩ := h
        exact ⟨c v, fun x hx => hconstB (hBc x hx v hv)⟩
      · exact ⟨0, fun x hx => (h ⟨x, hx⟩).elim⟩
    let L : Finset (Fin 6) := {c a, k}
    let U : Finset (Fin 6) := Finset.univ \ L
    have hcW (x) (hx : x ∈ W) : c x ∈ L := by
      rw [← hPQ] at hx
      rcases Finset.mem_union.mp hx with hx | hx
      · have hxA : x ∈ A := (Finset.mem_inter.mp (hAT.symm ▸ hx)).1
        simp [L, hcA x hxA a haA]
      · have hxB : x ∈ B := (Finset.mem_inter.mp (hBT.symm ▸ hx)).1
        simp [L, hk x hxB]
    have hL : L.card ≤ 2 := by
      by_cases he : c a = k
      · simp [L, he]
      · have hn : c a ∉ ({k} : Finset (Fin 6)) := by simpa using he
        change (insert (c a) ({k} : Finset (Fin 6))).card ≤ 2
        first
        | rw [Finset.card_insert_of_notMem hn]
          simp
        | rw [Finset.card_insert_of_not_mem hn]
          simp
        | simp [he]
    have hLU : L ∪ U = Finset.univ := by
      ext x
      by_cases hx : x ∈ L <;> simp [U, hx]
    have hdis : Disjoint L U := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      have hy' : x ∈ (Finset.univ : Finset (Fin 6)) \ L := hy
      exact (Finset.mem_sdiff.mp hy').2 hx
    have hU : 4 ≤ U.card := by
      have hh := Finset.card_union_of_disjoint hdis
      rw [hLU] at hh
      have h6 : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
      omega
    obtain ⟨K, hKU, hK⟩ := Finset.exists_subset_card_eq hU
    let S := D.filter (fun v => c v ∈ K)
    obtain ⟨h, hhK, hhE, hhS⟩ := hext S K c
      (fun _ hx => (Finset.mem_filter.mp hx).1) hK
      (fun _ hx => (Finset.mem_filter.mp hx).2)
      (fun x hx y hy e => hcY x
        ((hboundary x).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1).1 y
        ((hboundary y).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1).1 e)
    have hcross {x y : Fin G.n} (hx : x ∈ E) (hy : y ∉ E)
        (e : G.graph.Adj x y) : h x ≠ c y := by
      by_cases hyW : y ∈ W
      · intro he
        exact (Finset.mem_sdiff.mp (hKU (hhK x hx))).2 (he.symm ▸ hcW y hyW)
      · have hyT : y ∈ T := (hboundary y).mpr ⟨hy, x, hx, e⟩
        by_cases hyK : c y ∈ K
        · exact hhS x hx y (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyT, hyW⟩, hyK⟩) e
        · intro he
          exact hyK (he ▸ hhK x hx)
    have hnc : ¬ G.graph.Colorable 6 := by
      first
      | exact hc.1
      | exact hc.not_sixColourable
      | exact?
    let f : Fin G.n → Fin 6 := fun x => if x ∈ E then h x else c x
    apply hnc
    refine ⟨⟨f, ?_⟩⟩
    intro x y e
    change f x ≠ f y
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E
    · simpa [f, hx, hy] using hhE x hx y hy e
    · simpa [f, hx, hy] using hcross hx hy e
    · simpa [f, hx, hy] using (hcross hy hx e.symm).symm
    · simpa [f, hx, hy] using hcY x hx y hy e
  have useLarge (P Q : Finset (Fin G.n)) (hPQ : P ∪ Q = W)
      (hdis : Disjoint P Q) (hP : 3 ≤ P.card)
      (hiP : G.graph.IsIndepSet (↑P : Set (Fin G.n)))
      (hiQ : G.graph.IsIndepSet (↑Q : Set (Fin G.n))) : False := by
    have hPT : P ⊆ T := fun x hx => hWT (hPQ ▸ Finset.mem_union.mpr (Or.inl hx))
    have hQT : Q ⊆ T := fun x hx => hWT (hPQ ▸ Finset.mem_union.mpr (Or.inr hx))
    refine useBags P Q (E ∪ P) Q hPQ (by omega) hiP hiQ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx
      exact (Finset.mem_union.mp hx).elim
        (fun he => Finset.mem_union.mpr (Or.inl he))
        (fun hp' => Finset.mem_union.mpr (Or.inr (hPT hp')))
    · exact fun x hx => Finset.mem_union.mpr (Or.inr (hQT hx))
    · refine Finset.disjoint_left.mpr ?_
      intro x hx hq
      rcases Finset.mem_union.mp hx with he | hp'
      · exact ((hboundary x).mp (hQT hq)).1 he
      · exact Finset.disjoint_left.mp hdis hp' hq
    · ext x
      constructor
      · intro hx
        obtain ⟨hx, ht⟩ := Finset.mem_inter.mp hx
        exact (Finset.mem_union.mp hx).resolve_left ((hboundary x).mp ht).1
      · intro hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hx), hPT hx⟩
    · exact Finset.inter_eq_left.mpr hQT
    · have reach (x) (hx : x ∈ E ∪ P) :
          ∃ a ∈ E, Within G.graph (fun z => z ∈ E ∪ P) a x := by
        rcases Finset.mem_union.mp hx with he | hp'
        · exact ⟨x, he, .refl hx⟩
        · obtain ⟨a, ha, e⟩ := ((hboundary x).mp (hPT hp')).2
          exact ⟨a, ha, .step (.refl (Finset.mem_union.mpr (Or.inl ha))) e hx⟩
      intro x hx y hy
      obtain ⟨a, ha, hax⟩ := reach x hx
      obtain ⟨b, hb, hby⟩ := reach y hy
      exact hax.reverse.trans (((hEC a ha b hb).mono
        (fun z hz => Finset.mem_union.mpr (Or.inl hz))).trans hby)
    · intro x hx y hy
      by_cases he : x = y
      · subst y
        exact .refl hx
      · have hcard : Q.card ≤ 1 := by
          have hh := Finset.card_union_of_disjoint hdis
          rw [hPQ, hW] at hh
          omega
        have hsub : ({x, y} : Finset (Fin G.n)) ⊆ Q := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz
          · simpa [hz] using hx
          · simpa [hz] using hy
        have hh := Finset.card_le_card hsub
        have hxy : ({x, y} : Finset (Fin G.n)).card = 2 := by simp [he]
        omega
  let P := W.filter (fun x => p x = false)
  let Q := W.filter (fun x => p x = true)
  have hPQ : P ∪ Q = W := by
    ext x
    cases h : p x <;> simp [P, Q, h]
  have hdis : Disjoint P Q := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have hpx := (Finset.mem_filter.mp hx).2
    have hpy := (Finset.mem_filter.mp hy).2
    rw [hpx] at hpy
    simp at hpy
  have hind (b : Bool) :
      G.graph.IsIndepSet (↑(W.filter (fun x => p x = b)) : Set (Fin G.n)) := by
    intro x hx y hy _ e
    obtain ⟨hxW, hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyW, hy'⟩ := Finset.mem_filter.mp hy
    exact hp x hxW y hyW e (hx'.trans hy'.symm)
  by_cases hPbig : 3 ≤ P.card
  · exact useLarge P Q hPQ hdis hPbig (hind false) (hind true)
  by_cases hQbig : 3 ≤ Q.card
  · exact useLarge Q P ((Finset.union_comm Q P).trans hPQ) hdis.symm hQbig
      (hind true) (hind false)
  have hsum := Finset.card_union_of_disjoint hdis
  rw [hPQ, hW] at hsum
  have hP2 : P.card = 2 := by omega
  have hQ2 : Q.card = 2 := by omega
  have hex : ∃ A B : Finset (Fin G.n), A ⊆ E ∪ T ∧ B ⊆ E ∪ T ∧ Disjoint A B ∧
      A ∩ T = P ∧ B ∩ T = Q ∧
      (∀ Z ∈ [A,B], ∀ x ∈ Z, ∀ y ∈ Z, Within G.graph (fun z => z ∈ Z) x y) := by
    by_contra hn
    exact hnotEuler (hweb P Q hPQ hdis hP2 hQ2 (hind false) (hind true) hn)
  obtain ⟨A, B, hA, hB, hAB, hAT, hBT, hpaths⟩ := hex
  exact useBags P Q A B hPQ (by omega) (hind false) (hind true)
    hA hB hAB hAT hBT (hpaths A (by simp)) (hpaths B (by simp))

end PaperFour.CriticalSixTwoSetsExcludeThreePinDiskFromWeb

#print axioms PaperFour.CriticalSixTwoSetsExcludeThreePinDiskFromWeb.critical_six_two_sets_exclude_three_pin_disk_from_web
