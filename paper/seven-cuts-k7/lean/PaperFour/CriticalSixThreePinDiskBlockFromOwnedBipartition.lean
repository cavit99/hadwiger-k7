import PaperFour.TwoBlockRetainedColour

namespace PaperFour.CriticalSixThreePinDiskBlockFromOwnedBipartition
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_three_pin_disk_block_from_owned_bipartition : ∀ (G : Graph) (E W : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → E.Nonempty → (∀ x ∈ E, ∀ y ∈ E, Within G.graph (fun z => z ∈ E) x y) → let T := G.boundary E; T.card = 7 → W ⊆ T → W.card = 4 → ((∃ U ⊆ W, U.card = 3 ∧ G.graph.IsIndepSet (↑U : Set (Fin G.n))) ∨ (∃ P Q X Y : Finset (Fin G.n), P ∪ Q = W ∧ Disjoint P Q ∧ P.card = 2 ∧ Q.card = 2 ∧ G.graph.IsIndepSet (↑P : Set (Fin G.n)) ∧ G.graph.IsIndepSet (↑Q : Set (Fin G.n)) ∧ X ⊆ E ∪ T ∧ Y ⊆ E ∪ T ∧ Disjoint X Y ∧ X ∩ T = P ∧ Y ∩ T = Q ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z, ∀ y ∈ Z, Within G.graph (fun z => z ∈ Z) x y))) → (∀ (S : Finset (Fin G.n)) (K : Finset (Fin 6)) (g : Fin G.n → Fin 6), S ⊆ T \ W → K.card = 4 → (∀ s ∈ S, g s ∈ K) → (∀ x ∈ S, ∀ y ∈ S, G.graph.Adj x y → g x ≠ g y) → ∃ h : Fin G.n → Fin 6, (∀ x ∈ E, h x ∈ K) ∧ (∀ x ∈ E, ∀ y ∈ E, G.graph.Adj x y → h x ≠ h y) ∧ (∀ x ∈ E, ∀ y ∈ S, G.graph.Adj x y → h x ≠ g y)) → False := by
  classical
  intro G E W hcrit hE hconn T hT hWT hW hshape hext
  have hbdy (v : Fin G.n) :
      v ∈ T ↔ v ∉ E ∧ ∃ x ∈ E, G.graph.Adj x v := by
    change v ∈ G.boundary E ↔ _
    first
    | exact mem_vertexBoundary G.graph E v
    | exact G.mem_boundary E v
    | exact G.mem_boundary v E
    | simp [C21.Graph.mem_boundary, C21.Graph.mem_neighbours,
        Finset.Nonempty, SimpleGraph.adj_comm, and_comm] <;> aesop
    | simp [C21.Graph.boundary, C21.Graph.mem_neighbours,
        Finset.Nonempty, SimpleGraph.adj_comm, and_comm] <;> aesop
    | simp [C21.Graph.boundary, C21.Graph.mem_neighbours,
        ← Finset.nonempty_iff_ne_empty, Finset.Nonempty,
        SimpleGraph.adj_comm, and_comm] <;> aesop
    | exact?
  let B : Finset (Fin G.n) := Finset.univ \ (E ∪ T)
  have hout (v : Fin G.n) : v ∈ B ∪ T ↔ v ∉ E := by
    by_cases hv : v ∈ T
    · simp [hv, ((hbdy v).mp hv).1]
    · simp [B, hv]
  have hdE : Disjoint E (B ∪ T) := by
    apply Finset.disjoint_left.mpr
    intro v hv hbt
    exact (hout v).mp hbt hv
  let Good (f : Fin G.n → Fin 6) (R : Finset (Fin 6)) : Prop :=
    R.card ≤ 2 ∧
      (∀ x ∉ E, ∀ y ∉ E, G.graph.Adj x y → f x ≠ f y) ∧
      ∀ w ∈ W, f w ∈ R
  have retain (P Q X Y : Finset (Fin G.n))
      (hcover : W ⊆ P ∪ Q) (hP : 2 ≤ P.card) (hQ : Q.Nonempty)
      (hiP : G.graph.IsIndepSet (↑P : Set (Fin G.n)))
      (hiQ : G.graph.IsIndepSet (↑Q : Set (Fin G.n)))
      (hX : X ⊆ E ∪ T) (hY : Y ⊆ E ∪ T) (hd : Disjoint X Y)
      (hXT : X ∩ T = P) (hYT : Y ∩ T = Q)
      (hc : ∀ Z ∈ [X,Y], ∀ x ∈ Z, ∀ y ∈ Z, Within G.graph (fun z => z ∈ Z) x y) :
      ∃ f R, Good f R := by
    have hPX : P ⊆ X := by
      rw [← hXT]
      exact Finset.inter_subset_left
    have hQY : Q ⊆ Y := by
      rw [← hYT]
      exact Finset.inter_subset_left
    have hpne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hpne
    obtain ⟨q, hq⟩ := hQ
    have hbags : ∀ Z ∈ [X,Y],
        (∀ x ∈ Z, ∀ y ∈ Z, Within G.graph (fun z => z ∈ Z) x y) ∧
        G.graph.IsIndepSet (↑(Z ∩ T) : Set (Fin G.n)) := by
      intro Z hZ
      refine ⟨hc Z hZ, ?_⟩
      rcases List.mem_cons.mp hZ with he | hzy
      · rw [he, hXT]
        exact hiP
      · have he : Z = Y := List.mem_singleton.mp hzy
        rw [he, hYT]
        exact hiQ
    obtain ⟨f, hf, hblock⟩ :=
      PaperFour.TwoBlockRetainedColour.two_block_retained_colour
        G T E B X Y hcrit hdE hX hY hd
        (hP.trans (Finset.card_le_card hPX)) ⟨q, hQY hq⟩ hbags
    have hpT : p ∈ X ∩ T := by rwa [hXT]
    have hqT : q ∈ Y ∩ T := by rwa [hYT]
    refine ⟨f, {f p, f q}, ?_, ?_, ?_⟩
    · by_cases he : f p = f q
      · simp [he]
      · rw [Finset.card_insert_of_notMem (by simpa using he)] <;> simp
    · intro x hx y hy hxy
      exact hf x ((hout x).mpr hx) y ((hout y).mpr hy) hxy
    · intro w hw
      rcases Finset.mem_union.mp (hcover hw) with hwP | hwQ
      · have hwT : w ∈ X ∩ T := by rwa [hXT]
        have he := (hblock X (by simp) p hpT).1 w hwT
        simp [← he]
      · have hwT : w ∈ Y ∩ T := by rwa [hYT]
        have he := (hblock Y (by simp) q hqT).1 w hwT
        simp [← he]
  obtain ⟨f, R, hR, hf, hwR⟩ : ∃ f R, Good f R := by
    rcases hshape with ⟨U, hUW, hU, hiU⟩ |
      ⟨P, Q, X, Y, hcover, _, hP, hQ, hiP, hiQ, hX, hY, hd, hXT, hYT, hc⟩
    · have hrest : (W \ U).card = 1 := by
        rw [Finset.card_sdiff_of_subset hUW, hW, hU]
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hrest
      have hqd : q ∈ W \ U := by rw [hq]; simp
      have hqT : q ∈ T := hWT (Finset.mem_sdiff.mp hqd).1
      have hqU : q ∉ U := (Finset.mem_sdiff.mp hqd).2
      have hUT : U ⊆ T := by
        intro v hv
        exact hWT (hUW hv)
      have hXT : (E ∪ U) ∩ T = U := by
        ext v
        constructor
        · intro hv
          obtain ⟨hvEU, hvT⟩ := Finset.mem_inter.mp hv
          exact (Finset.mem_union.mp hvEU).resolve_left ((hbdy v).mp hvT).1
        · intro hv
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hv), hUT hv⟩
      have hYT : ({q} : Finset (Fin G.n)) ∩ T = {q} := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨And.left, fun hv => ⟨hv, hv.symm ▸ hqT⟩⟩
      have hd : Disjoint (E ∪ U) ({q} : Finset (Fin G.n)) := by
        apply Finset.disjoint_left.mpr
        intro v hv hvq
        rw [Finset.mem_singleton.mp hvq] at hv
        exact (Finset.mem_union.mp hv).elim ((hbdy q).mp hqT).1 hqU
      have hiq : G.graph.IsIndepSet (↑({q} : Finset (Fin G.n)) : Set (Fin G.n)) := by
        intro x hx y hy hne
        have hxq : x = q := by simpa using hx
        have hyq : y = q := by simpa using hy
        exact False.elim (hne (hxq.trans hyq.symm))
      refine retain U {q} (E ∪ U) {q} ?_ (by omega) ⟨q, by simp⟩ hiU hiq
        ?_ ?_ hd hXT hYT ?_
      · intro v hv
        by_cases hvU : v ∈ U
        · exact Finset.mem_union.mpr (Or.inl hvU)
        · have hvq : v ∈ W \ U := Finset.mem_sdiff.mpr ⟨hv, hvU⟩
          rw [hq] at hvq
          exact Finset.mem_union.mpr (Or.inr hvq)
      · intro v hv
        rcases Finset.mem_union.mp hv with hvE | hvU
        · exact Finset.mem_union.mpr (Or.inl hvE)
        · exact Finset.mem_union.mpr (Or.inr (hUT hvU))
      · intro v hv
        have he := Finset.mem_singleton.mp hv
        exact Finset.mem_union.mpr (Or.inr (he.symm ▸ hqT))
      · obtain ⟨a, ha⟩ := hE
        have hlift (v) (hv : v ∈ E ∪ U) :
            Within G.graph (fun z => z ∈ E ∪ U) a v := by
          rcases Finset.mem_union.mp hv with hvE | hvU
          · exact (hconn a ha v hvE).mono
              (fun _ hz => Finset.mem_union.mpr (Or.inl hz))
          · obtain ⟨b, hb, hbv⟩ := ((hbdy v).mp (hUT hvU)).2
            have hab : Within G.graph (fun z => z ∈ E ∪ U) a b :=
              (hconn a ha b hb).mono (fun _ hz => Finset.mem_union.mpr (Or.inl hz))
            exact hab.step hbv hv
        intro Z hZ
        rcases List.mem_cons.mp hZ with he | hzq
        · rw [he]
          intro x hx y hy
          exact (hlift x hx).reverse.trans (hlift y hy)
        · have he : Z = {q} := List.mem_singleton.mp hzq
          rw [he]
          intro x hx y hy
          have hxy := (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
          rw [← hxy]
          exact .refl hx
    · exact retain P Q X Y (by rw [hcover]) (by omega)
        (Finset.card_pos.mp (by omega)) hiP hiQ hX hY hd hXT hYT hc
  let S := (T \ W).filter (fun v => f v ∉ R)
  let M := S.image f
  let D : Finset (Fin 6) := Finset.univ \ R
  have hS : S ⊆ T \ W := by
    intro v hv
    exact (Finset.mem_filter.mp hv).1
  have hM : M.card ≤ 3 := calc
    M.card ≤ S.card := Finset.card_image_le
    _ ≤ (T \ W).card := Finset.card_le_card hS
    _ = 3 := by rw [Finset.card_sdiff_of_subset hWT, hT, hW]
  have hD : D.card = 6 - R.card := by
    change (Finset.univ \ R).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R)] <;> simp
  have hMD : M ⊆ D := by
    intro i hi
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hi
    rw [← he]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
  have hroom : 4 - M.card ≤ (D \ M).card := by
    rw [Finset.card_sdiff_of_subset hMD]
    omega
  obtain ⟨L, hL, hLc⟩ : ∃ L ⊆ D \ M, L.card = 4 - M.card := by
    exact Finset.exists_subset_card_eq hroom
  let K := M ∪ L
  have hK : K.card = 4 := by
    have hd : Disjoint M L := by
      apply Finset.disjoint_left.mpr
      intro i hm hl
      exact (Finset.mem_sdiff.mp (hL hl)).2 hm
    change (M ∪ L).card = 4
    rw [Finset.card_union_of_disjoint hd, hLc]
    omega
  have hKD : K ⊆ D := by
    intro i hi
    exact (Finset.mem_union.mp hi).elim (fun hm => hMD hm)
      (fun hl => (Finset.mem_sdiff.mp (hL hl)).1)
  have hSK : ∀ v ∈ S, f v ∈ K := by
    intro v hv
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨v, hv, rfl⟩))
  have hSout : ∀ v ∈ S, v ∉ E := by
    intro v hv
    exact ((hbdy v).mp (Finset.mem_sdiff.mp (hS hv)).1).1
  obtain ⟨h, hhK, hh, hhS⟩ := hext S K f hS hK hSK
    (fun x hx y hy hxy => hf x (hSout x hx) y (hSout y hy) hxy)
  have hcross : ∀ x ∈ E, ∀ y ∉ E, G.graph.Adj x y → h x ≠ f y := by
    intro x hx y hy hxy
    have hyT : y ∈ T := (hbdy y).mpr ⟨hy, x, hx, hxy⟩
    by_cases hyR : f y ∈ R
    · intro he
      have hn := (Finset.mem_sdiff.mp (hKD (hhK x hx))).2
      rw [he] at hn
      exact hn hyR
    · have hyW : y ∉ W := fun hw => hyR (hwR y hw)
      exact hhS x hx y
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyT, hyW⟩, hyR⟩) hxy
  let c : Fin G.n → Fin 6 := fun v => if v ∈ E then h v else f v
  have hc : ∀ x y, G.graph.Adj x y → c x ≠ c y := by
    intro x y hxy
    by_cases hx : x ∈ E <;> by_cases hy : y ∈ E
    · simpa [c, hx, hy] using hh x hx y hy hxy
    · simpa [c, hx, hy] using hcross x hx y hy hxy
    · simpa [c, hx, hy] using (hcross y hy x hx hxy.symm).symm
    · simpa [c, hx, hy] using hf x hx y hy hxy
  have hcol : G.graph.Colorable 6 := by
    refine ⟨⟨c, ?_⟩⟩
    intro a b hab
    exact hc a b hab
  first
  | exact hcrit.1 hcol
  | exact hcrit.1 ⟨c, hc⟩
  | exact hcrit.1 ⟨c, fun hab => hc _ _ hab⟩
  | exact hcrit.2 hcol
  | unfold SevenColour.CriticalAt at hcrit
    aesop
  | have hC : G.Critical := by first | exact hcrit | exact?
    exact ((C21.Graph.critical_iff_paper2 G).mp hC).1 hcol

end PaperFour.CriticalSixThreePinDiskBlockFromOwnedBipartition

#print axioms PaperFour.CriticalSixThreePinDiskBlockFromOwnedBipartition.critical_six_three_pin_disk_block_from_owned_bipartition
