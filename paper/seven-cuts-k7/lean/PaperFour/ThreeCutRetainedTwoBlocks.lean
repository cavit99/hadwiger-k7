import PaperFour.Cuts
import PaperFour.SideComponent
import PaperFour.TwoBlockRetainedColour

namespace PaperFour.ThreeCutRetainedTwoBlocks
open C21 C21.Graph Finset
open scoped Classical
theorem three_cut_retained_two_blocks : ∀ (G : Graph) (T U P : Finset (Fin G.n)) (a b c : Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → a ∉ T → b ∉ T → c ∉ T → ¬ Within G.graph (fun z => z ∉ T) a b → ¬ Within G.graph (fun z => z ∉ T) a c → ¬ Within G.graph (fun z => z ∉ T) b c → U ⊆ T → P ⊆ T → U.Nonempty → P.Nonempty → Disjoint U P → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑P : Set (Fin G.n)) → let A := (Finset.univ : Finset (Fin G.n)).filter (fun x => Within G.graph (fun z => z ∉ T) a x); ∃ f : Fin G.n → Fin 6, (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ u ∈ U, ∀ x ∈ T, f u = f x ↔ x ∈ U) ∧ (∀ p ∈ P, ∀ x ∈ T, f p = f x ↔ x ∈ P) := by
  classical
  intro G T U P a b c hcrit hk hT ha hb hc hab hac hbc hUT hPT hUn hPn hUP hiU hiP
  let C (r : Fin G.n) : Finset (Fin G.n) :=
    Finset.univ.filter (fun x => Within G.graph (fun z => z ∉ T) r x)
  have hmem (r x : Fin G.n) :
      x ∈ C r ↔ Within G.graph (fun z => z ∉ T) r x := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
  have hroot {r : Fin G.n} (hr : r ∉ T) : r ∈ C r :=
    (hmem r r).2 (.refl hr)
  have hout {r x : Fin G.n} (hx : x ∈ C r) : x ∉ T :=
    ((hmem r x).1 hx).finish
  have hdis {r s : Fin G.n} (hrs : ¬ Within G.graph (fun z => z ∉ T) r s) :
      Disjoint (C r) (C s) := by
    refine Finset.disjoint_left.2 ?_
    intro x hx hy
    exact hrs (((hmem r x).1 hx).trans ((hmem s x).1 hy).reverse)
  have hsep {r s : Fin G.n} (hrs : ¬ Within G.graph (fun z => z ∉ T) r s) :
      G.Separated (C r) (C s) := by
    refine ⟨hdis hrs, ?_⟩
    intro x hx y hy hxy
    have hp : Within G.graph (fun z => z ∉ T) r y :=
      .step ((hmem r x).1 hx) hxy (hout hy)
    exact hrs (hp.trans ((hmem s y).1 hy).reverse)
  have hboundary (S : Finset (Fin G.n)) (v : Fin G.n) :
      v ∈ G.boundary S ↔ v ∉ S ∧ ∃ w ∈ S, G.graph.Adj w v := by
    first
    | exact mem_vertexBoundary G.graph S v
    | exact C21.mem_vertexBoundary G.graph S v
    | exact G.mem_boundary S v
    | simpa [C21.Graph.boundary, C21.Graph.mem_neighbours, and_comm, SimpleGraph.adj_comm]
    | exact?
  have hbnd (r : Fin G.n) : G.boundary (C r) ⊆ T := by
    intro t ht
    by_contra htT
    obtain ⟨htC, x, hx, hxt⟩ := (hboundary (C r) t).1 ht
    exact htC ((hmem r t).2 (.step ((hmem r x).1 hx) hxt htT))
  have hcontact {r s : Fin G.n} (hr : r ∉ T) (hs : s ∉ T)
      (hrs : ¬ Within G.graph (fun z => z ∉ T) r s) :
      ∀ t ∈ T, ∃ x ∈ C r, G.graph.Adj x t := by
    have hle : 7 ≤ (G.boundary (C r)).card :=
      hk.2 (C r) (C s) ⟨r, hroot hr⟩ ⟨s, hroot hs⟩ (hsep hrs)
    have heq : G.boundary (C r) = T :=
      Finset.eq_of_subset_of_card_le (hbnd r) (by simpa only [hT] using hle)
    intro t ht
    have ht' : t ∈ G.boundary (C r) := by rwa [heq]
    exact ((hboundary (C r) t).1 ht').2
  have hbt := hcontact hb hc hbc
  have hct := hcontact hc hb (fun p => hbc p.reverse)
  have hconnected (r : Fin G.n) (D : Finset (Fin G.n)) (hr : r ∉ T)
      (hD : ∀ t ∈ D, ∃ x ∈ C r, G.graph.Adj x t) :
      ∀ x ∈ C r ∪ D, ∀ y ∈ C r ∪ D,
        Within G.graph (fun z => z ∈ C r ∪ D) x y := by
    have hin (x : Fin G.n) (hx : x ∈ C r) :
        Within G.graph (fun z => z ∈ C r ∪ D) r x :=
      (SideComponent.side_connected G T (C r) r (hmem r) (hroot hr) hx).mono
        (fun _ hz => Finset.mem_union.2 (Or.inl hz))
    have hreach (x : Fin G.n) (hx : x ∈ C r ∪ D) :
        Within G.graph (fun z => z ∈ C r ∪ D) r x := by
      rcases Finset.mem_union.1 hx with hxC | hxD
      · exact hin x hxC
      · obtain ⟨y, hy, hyx⟩ := hD x hxD
        exact .step (hin y hy) hyx hx
    intro x hx y hy
    exact (hreach x hx).reverse.trans (hreach y hy)
  have hinter (r : Fin G.n) (D : Finset (Fin G.n)) (hD : D ⊆ T) :
      (C r ∪ D) ∩ T = D := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx, ht⟩ := Finset.mem_inter.1 hx
      rcases Finset.mem_union.1 hx with hxC | hxD
      · exact (hout hxC ht).elim
      · exact hxD
    · intro hx
      exact Finset.mem_inter.2 ⟨Finset.mem_union.2 (Or.inr hx), hD hx⟩
  let X := C b ∪ U
  let Y := C c ∪ P
  have hXT : X ∩ T = U := hinter b U hUT
  have hYT : Y ∩ T = P := hinter c P hPT
  have hretDis : Disjoint (C b ∪ C c) (C a ∪ T) := by
    refine Finset.disjoint_left.2 ?_
    intro x hx hy
    rcases Finset.mem_union.1 hx with hxb | hxc
    · rcases Finset.mem_union.1 hy with hxa | hxt
      · exact Finset.disjoint_left.1 (hdis hab) hxa hxb
      · exact hout hxb hxt
    · rcases Finset.mem_union.1 hy with hxa | hxt
      · exact Finset.disjoint_left.1 (hdis hac) hxa hxc
      · exact hout hxc hxt
  have hXsub : X ⊆ (C b ∪ C c) ∪ T := by
    intro x hx
    change x ∈ C b ∪ U at hx
    rcases Finset.mem_union.1 hx with hxb | hxu
    · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl hxb)))
    · exact Finset.mem_union.2 (Or.inr (hUT hxu))
  have hYsub : Y ⊆ (C b ∪ C c) ∪ T := by
    intro x hx
    change x ∈ C c ∪ P at hx
    rcases Finset.mem_union.1 hx with hxc | hxp
    · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr hxc)))
    · exact Finset.mem_union.2 (Or.inr (hPT hxp))
  have hXY : Disjoint X Y := by
    change Disjoint (C b ∪ U) (C c ∪ P)
    refine Finset.disjoint_left.2 ?_
    intro x hx hy
    rcases Finset.mem_union.1 hx with hxb | hxu
    · rcases Finset.mem_union.1 hy with hxc | hxp
      · exact Finset.disjoint_left.1 (hdis hbc) hxb hxc
      · exact hout hxb (hPT hxp)
    · rcases Finset.mem_union.1 hy with hxc | hxp
      · exact hout hxc (hUT hxu)
      · exact Finset.disjoint_left.1 hUP hxu hxp
  obtain ⟨u, hu⟩ := hUn
  have hbu : b ≠ u := by
    intro he
    apply hb
    rw [he]
    exact hUT hu
  have hXcard : 2 ≤ X.card := by
    have hsub : ({b, u} : Finset (Fin G.n)) ⊆ X := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      change x ∈ C b ∪ U
      rcases hx with he | he
      · rw [he]
        exact Finset.mem_union.2 (Or.inl (hroot hb))
      · rw [he]
        exact Finset.mem_union.2 (Or.inr hu)
    first
    | simpa [hbu] using Finset.card_le_card hsub
    | simpa only [Finset.card_pair hbu] using Finset.card_le_card hsub
  have hYne : Y.Nonempty :=
    ⟨c, show c ∈ C c ∪ P from Finset.mem_union.2 (Or.inl (hroot hc))⟩
  have hblocks : ∀ W ∈ [X, Y],
      (∀ x ∈ W, ∀ y ∈ W, Within G.graph (fun z => z ∈ W) x y) ∧
        G.graph.IsIndepSet (↑(W ∩ T) : Set (Fin G.n)) := by
    intro W hW
    have hcases : W = X ∨ W = Y := by simpa using hW
    rcases hcases with he | he
    · rw [he, hXT]
      exact ⟨hconnected b U hb (fun t ht => hbt t (hUT ht)), hiU⟩
    · rw [he, hYT]
      exact ⟨hconnected c P hc (fun t ht => hct t (hPT ht)), hiP⟩
  obtain ⟨f, hf, hret⟩ :=
    TwoBlockRetainedColour.two_block_retained_colour G T (C b ∪ C c) (C a) X Y
      hcrit hretDis hXsub hYsub hXY hXcard hYne hblocks
  have hprivate (r : Fin G.n) (D W : Finset (Fin G.n))
      (hW : W ∈ [X, Y]) (hWD : W = C r ∪ D) (hWT : W ∩ T = D)
      (htouch : ∀ t ∈ T, ∃ w ∈ C r, G.graph.Adj w t) :
      ∀ v ∈ D, ∀ t ∈ T, f v = f t ↔ t ∈ D := by
    intro v hv t ht
    have hvW : v ∈ W ∩ T := by rwa [hWT]
    obtain ⟨hsame, hdiff⟩ := hret W hW v hvW
    constructor
    · intro he
      by_contra hnot
      have htW : t ∉ W := by
        intro htW
        apply hnot
        rw [← hWT]
        exact Finset.mem_inter.2 ⟨htW, ht⟩
      obtain ⟨w, hw, hwt⟩ := htouch t ht
      have hwW : w ∈ W := by
        rw [hWD]
        exact Finset.mem_union.2 (Or.inl hw)
      exact hdiff t (Finset.mem_union.2 (Or.inr ht)) htW ⟨w, hwW, hwt⟩ he
    · intro htD
      exact hsame t (by rwa [hWT])
  exact ⟨f, hf, hprivate b U X (by simp) rfl hXT hbt,
    hprivate c P Y (by simp) rfl hYT hct⟩

end PaperFour.ThreeCutRetainedTwoBlocks

#print axioms PaperFour.ThreeCutRetainedTwoBlocks.three_cut_retained_two_blocks
