import PaperFour.AllGlue
import PaperFour.ThreeCutLinkedPattern

namespace PaperFour.ThreeCutTwoLinkingComponentsClose
open C21 C21.Graph Finset
open scoped Classical
theorem three_cut_two_linking_components_close : ∀ (G : Graph) (T U P Q : Finset (Fin G.n)) (a b c v w : Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → a ∉ T → b ∉ T → c ∉ T → ¬ Within G.graph (fun z => z ∉ T) a b → ¬ Within G.graph (fun z => z ∉ T) a c → ¬ Within G.graph (fun z => z ∉ T) b c → U ⊆ T → P ⊆ T → Q ⊆ T → U.Nonempty → Disjoint U P → Disjoint U Q → Disjoint P Q → P.card = 2 → Q.card = 2 → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑P : Set (Fin G.n)) → G.graph.IsIndepSet (↑Q : Set (Fin G.n)) → let R := T \ (U ∪ P ∪ Q); (∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.graph.Adj x y) → (∃ p ∈ P, ∃ q ∈ Q, G.graph.Adj p q) → (∀ r ∈ R, (∃ p ∈ P, G.graph.Adj r p) ∧ (∃ q ∈ Q, G.graph.Adj r q)) → let S := fun x : Fin G.n => (Finset.univ : Finset (Fin G.n)).filter (fun y => Within G.graph (fun z => z ∉ T) x y); let linked := fun x : Fin G.n => ∃ X Y : Finset (Fin G.n), X ⊆ S x ∪ T ∧ Y ⊆ S x ∪ T ∧ Disjoint X Y ∧ X ∩ T = P ∧ Y ∩ T = Q ∧ (∀ Z ∈ [X,Y], ∀ p ∈ Z, ∀ q ∈ Z, Within G.graph (fun z => z ∈ Z) p q); v ∉ T → w ∉ T → ¬ Within G.graph (fun z => z ∉ T) v w → linked v → linked w → False := by
  classical
  intro G T U P Q a b c v w hcrit hconn hT ha hb hc hab hac hbc
    hU hP hQ hUne hUP hUQ hPQ hPcard hQcard hUi hPi hQi
    R hR hPQadj hRadj S linked hv hw hvw hlv hlw
  let W := fun x y : Fin G.n => Within G.graph (fun z => z ∉ T) x y
  have hshare {x y z : Fin G.n} (hxy : W x y) (hxz : W x z) : W y z :=
    Within.trans (Within.reverse hxy) hxz
  have hprovider (x : Fin G.n) : ∃ d, d ∉ T ∧ ¬ W x d ∧ linked d := by
    by_cases hxv : W x v
    · exact ⟨w, hw, fun hxw => hvw (hshare hxv hxw), hlw⟩
    · exact ⟨v, hv, hxv, hlv⟩
  have hthird (x d : Fin G.n) : ∃ r, r ∉ T ∧ ¬ W x r ∧ ¬ W d r := by
    by_cases hxa : W x a
    · by_cases hdb : W d b
      · exact ⟨c, hc, fun hxc => hac (hshare hxa hxc),
          fun hdc => hbc (hshare hdb hdc)⟩
      · exact ⟨b, hb, fun hxb => hab (hshare hxa hxb), hdb⟩
    · by_cases hda : W d a
      · by_cases hxb : W x b
        · exact ⟨c, hc, fun hxc => hbc (hshare hxb hxc),
            fun hdc => hac (hshare hda hdc)⟩
        · exact ⟨b, hb, hxb, fun hdb => hab (hshare hda hdb)⟩
      · exact ⟨a, ha, hxa, hda⟩
  have hlocal (x : Fin G.n) (hx : x ∉ T) :
      ∃ f : Fin G.n → Fin 6,
        (∀ y ∈ S x ∪ T, ∀ z ∈ S x ∪ T, G.graph.Adj y z → f y ≠ f z) ∧
        ∀ y ∈ T, ∀ z ∈ T, f y = f z ↔
          y = z ∨ y ∈ U ∧ z ∈ U ∨ y ∈ P ∧ z ∈ P ∨ y ∈ Q ∧ z ∈ Q := by
    obtain ⟨d, hd, hxd, hld⟩ := hprovider x
    obtain ⟨r, hr, hxr, hdr⟩ := hthird x d
    obtain ⟨X, Y, hX, hY, hXY, hXT, hYT, hpaths⟩ := hld
    have h := PaperFour.ThreeCutLinkedPattern.three_cut_linked_pattern
      G T U P Q x d r hcrit hconn hT hx hd hr hxd hxr hdr
      hU hP hQ hUne hUP hUQ hPQ hPcard hQcard hUi hPi hQi hR hPQadj hRadj
      X Y
      (by
        first
        | exact hX
        | intro z hz
          simpa [S] using hX hz)
      (by
        first
        | exact hY
        | intro z hz
          simpa [S] using hY hz)
      hXY hXT hYT hpaths
    first
    | exact h
    | simpa [S] using h
  have hmem (x y : Fin G.n) : y ∈ S x ∪ T ↔ y ∈ T ∨ W x y := by
    simp only [S, W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, or_comm]
  obtain ⟨base, hbase, hbaseEq⟩ := hlocal v hv
  have hproper : ∀ y ∈ T, ∀ z ∈ T, G.graph.Adj y z → base y ≠ base z := by
    intro y hy z hz hyz
    exact hbase y ((hmem v y).2 (Or.inl hy)) z ((hmem v z).2 (Or.inl hz)) hyz
  have hcol : G.graph.Colorable 6 := by
    apply PaperFour.AllGlue.component_glue G T base hproper
    intro x hx
    obtain ⟨f, hf, hfEq⟩ := hlocal x hx
    refine ⟨f, ?_, ?_⟩
    · intro y hy z hz hyz
      exact hf y ((hmem x y).2 hy) z ((hmem x z).2 hz) hyz
    · intro y hy z hz
      exact (hfEq y hy z hz).trans (hbaseEq y hy z hz).symm
  have hncol : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | cases hcrit <;> assumption
    | unfold SevenColour.CriticalAt at hcrit
      tauto
    | exact?
  exact hncol hcol

end PaperFour.ThreeCutTwoLinkingComponentsClose

#print axioms PaperFour.ThreeCutTwoLinkingComponentsClose.three_cut_two_linking_components_close
