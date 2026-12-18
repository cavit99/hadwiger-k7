import PaperFour.CriticalSixRimReservedColourGraft
import PaperFour.LinkedDoubleOwnedMatching
import PaperFour.TwoBlockRetainedColour

namespace PaperFour.CriticalSixOmittedPairConsecutiveContacts
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_omitted_pair_consecutive_contacts : ∀ (G : Graph) (C : Finset (Fin G.n)) (r : Fin 4 → Fin G.n) (H : SimpleGraph (Fin G.n)) (a b c : Fin G.n), SevenColour.CriticalAt 6 G → Function.Injective r → let T := G.boundary C; let S := (univ : Finset (Fin 4)).image r; S ⊆ T → T \ S = {a,b,c} → [a,b,c].Nodup → ¬ G.graph.Adj a b → (∀ i, H.Adj (r i) (r (i + 1))) → (∀ x ∈ C, ∀ y ∈ C, G.graph.Adj x y → H.Adj x y) → (∀ x ∈ C, ∀ i, G.graph.Adj x (r i) → H.Adj x (r i)) → (∀ (I : Finset (Fin 4)) (J : SimpleGraph (Sum (↥C) (↥I))), Nonempty (C21.Model J H) → ∃ k : Sum (↥C) (↥I) → Fin 4, ∀ x y, J.Adj x y → k x ≠ k y) → let linked := fun x y : Fin G.n => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ X ⊆ insert a (insert b C) ∧ Y ⊆ insert x (insert y C) ∧ a ∈ X ∧ b ∈ X ∧ x ∈ Y ∧ y ∈ Y ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); (∀ i : Fin 4, ¬ G.graph.Adj c (r i) → linked c (r i)) → (∀ i : Fin 4, ¬ G.graph.Adj (r i) (r (i + 1)) → linked (r i) (r (i + 1))) → (∀ i : Fin 4, G.graph.Adj c (r i)) ∧ (∀ i : Fin 4, G.graph.Adj (r i) (r (i + 1))) := by
  classical
  intro G C r H a b c hcrit hr T S hS hTS hnodup hnab
    hrim hinside hpin hmodels linked hcontact hconsecutive
  have hboundary (v : Fin G.n) :
      v ∈ G.boundary C ↔ v ∉ C ∧ ∃ u ∈ C, G.graph.Adj u v := by
    have hsym :
        (∃ u ∈ C, G.graph.Adj v u) ↔ ∃ u ∈ C, G.graph.Adj u v := by
      constructor
      · rintro ⟨u, hu, e⟩
        exact ⟨u, hu, e.symm⟩
      · rintro ⟨u, hu, e⟩
        exact ⟨u, hu, e.symm⟩
    first
    | simpa [hsym, and_comm]
    | simpa [C21.Graph.boundary, hsym, and_comm]
    | simpa [C21.Graph.boundary, C21.Graph.neighbours, hsym, and_comm]
    | simpa [C21.Graph.boundary, C21.Graph.neighbours, Finset.card_pos,
        Finset.Nonempty, SimpleGraph.adj_comm, and_comm, and_left_comm, and_assoc]
    | simpa [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
        Finset.card_pos, Finset.Nonempty, and_comm, and_left_comm, and_assoc]
    | rw [← hsym]
      simpa [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
        Finset.card_pos, Finset.Nonempty, and_comm, and_left_comm, and_assoc]
    | exact?
    | rw [← hsym]
      exact?
  have hTout (v : Fin G.n) (hv : v ∈ T) : v ∉ C :=
    ((hboundary v).mp hv).1
  have haO : a ∈ T \ S := by rw [hTS]; simp
  have hbO : b ∈ T \ S := by rw [hTS]; simp
  have hcO : c ∈ T \ S := by rw [hTS]; simp
  have haT : a ∈ T := (Finset.mem_sdiff.mp haO).1
  have hbT : b ∈ T := (Finset.mem_sdiff.mp hbO).1
  have hcT : c ∈ T := (Finset.mem_sdiff.mp hcO).1
  have hab : a ≠ b := by
    intro he
    exact (List.nodup_cons.mp hnodup).1 (by simp [he])
  have hrS (i : Fin 4) : r i ∈ S :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hScard : S.card ≤ 4 := by
    calc
      S.card ≤ (univ : Finset (Fin 4)).card := by apply Finset.card_image_le
      _ = 4 := by simp
  let B : Finset (Fin G.n) := univ \ C
  have hdisj : Disjoint C (B ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hzu
    rcases Finset.mem_union.mp hzu with hzB | hzT
    · have hz' : z ∈ (univ : Finset (Fin G.n)) \ C := hzB
      exact (Finset.mem_sdiff.mp hz').2 hz
    · exact hTout z hzT hz
  have houtside (z : Fin G.n) (hz : z ∉ C) : z ∈ B ∪ T :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩))
  have hbagSub (W : Finset (Fin G.n)) (x y : Fin G.n)
      (hx : x ∈ T) (hy : y ∈ T) (hW : W ⊆ insert x (insert y C)) :
      W ⊆ C ∪ T := by
    intro z hz
    have hm := hW hz
    simp only [Finset.mem_insert] at hm
    rcases hm with he | he | hzC
    · rw [he]
      exact Finset.mem_union.mpr (Or.inr hx)
    · rw [he]
      exact Finset.mem_union.mpr (Or.inr hy)
    · exact Finset.mem_union.mpr (Or.inl hzC)
  have hloop (z : Fin G.n) : ¬ G.graph.Adj z z := by
    first
    | exact G.graph.loopless.irrefl z
    | exact G.graph.irrefl
    | simp
  have hbagIndep (W : Finset (Fin G.n)) (x y : Fin G.n)
      (hW : W ⊆ insert x (insert y C)) (hn : ¬ G.graph.Adj x y) :
      G.graph.IsIndepSet (↑(W ∩ T) : Set (Fin G.n)) := by
    have hends (z : Fin G.n) (hz : z ∈ W ∩ T) : z = x ∨ z = y := by
      have hz' := Finset.mem_inter.mp hz
      have hzC := hTout z hz'.2
      simpa only [Finset.mem_insert, hzC, or_false] using hW hz'.1
    have hind (u : Fin G.n) (hu : u ∈ W ∩ T)
        (v : Fin G.n) (hv : v ∈ W ∩ T) : ¬ G.graph.Adj u v := by
      rcases hends u hu with he | he <;> rcases hends v hv with hf | hf
      · simpa only [he, hf] using hloop x
      · simpa only [he, hf] using hn
      · have hn' : ¬ G.graph.Adj y x := fun e => hn e.symm
        simpa only [he, hf] using hn'
      · simpa only [he, hf] using hloop y
    first
    | intro u hu v hv hne
      exact hind u hu v hv
    | intro u hu v hv hne
      exact ⟨hne, hind u hu v hv⟩
    | intro u hu v hv
      exact hind u hu v hv
  have hcolour (x y : Fin G.n) (hxT : x ∈ T) (hyT : y ∈ T)
      (hnxy : ¬ G.graph.Adj x y) (hl : linked x y) :
      ∃ g : Fin G.n → Fin 6,
        (∀ u ∉ C, ∀ v ∉ C, G.graph.Adj u v → g u ≠ g v) ∧
        g a = g b ∧ g x = g y := by
    obtain ⟨X, Y, hXY, hX, hY, haX, hbX, hxY, hyY, hXconn, hYconn⟩ := hl
    have hXcard : 2 ≤ X.card := by
      calc
        2 = ({a, b} : Finset (Fin G.n)).card := by
          have hnot : a ∉ ({b} : Finset (Fin G.n)) := by simpa using hab
          first
          | rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
          | rw [Finset.card_insert_of_not_mem hnot, Finset.card_singleton]
          | simp [hab]
        _ ≤ X.card := by
          apply Finset.card_le_card
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with he | he
          · rw [he]
            exact haX
          · rw [he]
            exact hbX
    have hbags :
        ∀ W ∈ [X, Y],
          (∀ u ∈ W, ∀ v ∈ W, Within G.graph (fun z => z ∈ W) u v) ∧
          G.graph.IsIndepSet (↑(W ∩ T) : Set (Fin G.n)) := by
      intro W hW
      simp at hW
      rcases hW with he | he
      · rw [he]
        exact ⟨hXconn, hbagIndep X a b hX hnab⟩
      · rw [he]
        exact ⟨hYconn, hbagIndep Y x y hY hnxy⟩
    obtain ⟨g, hg, hretain⟩ :=
      PaperFour.TwoBlockRetainedColour.two_block_retained_colour
        G T C B X Y hcrit hdisj (hbagSub X a b haT hbT hX)
        (hbagSub Y x y hxT hyT hY) hXY hXcard ⟨x, hxY⟩ hbags
    refine ⟨g, fun u hu v hv => hg u (houtside u hu) v (houtside v hv), ?_, ?_⟩
    · exact (hretain X (by simp) a (Finset.mem_inter.mpr ⟨haX, haT⟩)).1
        b (Finset.mem_inter.mpr ⟨hbX, hbT⟩)
    · exact (hretain Y (by simp) x (Finset.mem_inter.mpr ⟨hxY, hxT⟩)).1
        y (Finset.mem_inter.mpr ⟨hyY, hyT⟩)
  have hres (g : Fin G.n → Fin 6) (he : g a = g b) :
      ((T \ S).image g).card ≤ 2 := by
    calc
      ((T \ S).image g).card ≤ ({g b, g c} : Finset (Fin 6)).card := by
        apply Finset.card_le_card
        intro k hk
        obtain ⟨z, hz, hzk⟩ := Finset.mem_image.mp hk
        rw [hTS] at hz
        rw [← hzk]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with hza | hzb | hzc
        · rw [hza]
          exact Or.inl he
        · rw [hzb]
          exact Or.inl rfl
        · rw [hzc]
          exact Or.inr rfl
      _ ≤ ({g c} : Finset (Fin 6)).card + 1 := by
        first
        | exact Finset.card_insert_le _ _
        | exact Finset.card_insert_le
      _ = 2 := by simp
  have hsmall (g : Fin G.n → Fin 6) (v : Fin G.n) (hv : v ∈ S)
      (hm : v ∉ S.filter (fun z => g z ∉ (T \ S).image g)) :
      (S.filter (fun z => g z ∉ (T \ S).image g)).card ≤ 3 := by
    have hp : S.filter (fun z => g z ∉ (T \ S).image g) ⊂ S := by
      refine lt_of_le_of_ne (Finset.filter_subset _ _) ?_
      intro he
      apply hm
      rw [he]
      exact hv
    have hlt := Finset.card_lt_card hp
    omega
  have hgraft (g : Fin G.n → Fin 6)
      (hg : ∀ u ∉ C, ∀ v ∉ C, G.graph.Adj u v → g u ≠ g v)
      (he : g a = g b)
      (hU :
        let Z := (T \ S).image g
        let U := S.filter (fun z => g z ∉ Z)
        U.card ≤ 3 ∨ ∃ i : Fin 4,
          r i ∈ U ∧ r (i + 1) ∈ U ∧ g (r i) = g (r (i + 1))) : False := by
    apply PaperFour.CriticalSixRimReservedColourGraft.critical_six_rim_reserved_colour_graft
      G C r H g hcrit hr hS hrim hinside hpin hmodels hg
    have hz := hres g he
    by_cases hlow : ((T \ S).image g).card ≤ 1
    · exact Or.inl hlow
    · have htwo : ((T \ S).image g).card = 2 := by omega
      exact Or.inr ⟨htwo, hU⟩
  constructor
  · intro i
    by_contra hn
    obtain ⟨g, hg, habg, hcg⟩ :=
      hcolour c (r i) hcT (hS (hrS i)) hn (hcontact i hn)
    refine hgraft g hg habg (Or.inl (hsmall g (r i) (hrS i) ?_))
    intro hm
    have hcZ : g c ∈ (T \ S).image g := Finset.mem_image.mpr ⟨c, hcO, rfl⟩
    exact (Finset.mem_filter.mp hm).2 (hcg ▸ hcZ)
  · intro i
    by_contra hn
    obtain ⟨g, hg, habg, hrg⟩ :=
      hcolour (r i) (r (i + 1)) (hS (hrS i)) (hS (hrS (i + 1)))
        hn (hconsecutive i hn)
    apply hgraft g hg habg
    let U := S.filter (fun z => g z ∉ (T \ S).image g)
    change U.card ≤ 3 ∨ ∃ j : Fin 4,
      r j ∈ U ∧ r (j + 1) ∈ U ∧ g (r j) = g (r (j + 1))
    by_cases hi : r i ∈ U
    · by_cases hj : r (i + 1) ∈ U
      · exact Or.inr ⟨i, hi, hj, hrg⟩
      · exact Or.inl (hsmall g (r (i + 1)) (hrS (i + 1)) hj)
    · exact Or.inl (hsmall g (r i) (hrS i) hi)

end PaperFour.CriticalSixOmittedPairConsecutiveContacts

#print axioms PaperFour.CriticalSixOmittedPairConsecutiveContacts.critical_six_omitted_pair_consecutive_contacts
