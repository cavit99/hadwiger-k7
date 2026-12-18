import PaperFour.ThreeCutTwoLinkingComponentsClose

namespace PaperFour.ThreeCutSquareFixedMatchingTwoUnlinkedSides
open C21 C21.Graph Finset
open scoped Classical
theorem three_cut_square_fixed_matching_two_unlinked_sides : ∀ (G : Graph) (T U P Q : Finset (Fin G.n)) (a b c z : Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → a ∉ T → b ∉ T → c ∉ T → ¬ Within G.graph (fun w => w ∉ T) a b → ¬ Within G.graph (fun w => w ∉ T) a c → ¬ Within G.graph (fun w => w ∉ T) b c → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → T = U ∪ P ∪ Q ∪ {z} → U.card = 2 → P.card = 2 → Q.card = 2 → Disjoint U P → Disjoint U Q → Disjoint P Q → z ∉ U ∪ P ∪ Q → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑P : Set (Fin G.n)) → G.graph.IsIndepSet (↑Q : Set (Fin G.n)) → let C := fun (v : Fin G.n) => (univ : Finset (Fin G.n)).filter (fun x => Within G.graph (fun w => w ∉ T) v x); let linked := fun (v : Fin G.n) => ∃ X Y : Finset (Fin G.n), X ⊆ C v ∪ T ∧ Y ⊆ C v ∪ T ∧ Disjoint X Y ∧ X ∩ T = P ∧ Y ∩ T = Q ∧ (∀ S ∈ [X,Y], ∀ x ∈ S, ∀ y ∈ S, Within G.graph (fun w => w ∈ S) x y); ∃ r : Fin 3 → Fin G.n, (∀ i : Fin 3, r i ∈ ([a,b,c] : List (Fin G.n))) ∧ (∀ i j : Fin 3, i ≠ j → ¬ Within G.graph (fun w => w ∉ T) (r i) (r j)) ∧ ¬ linked (r 1) ∧ ¬ linked (r 2) := by
  classical
  intro G T U P Q a b c z hcrit hk hcard ha hb hc hab hac hbc hstab hparts
    hU hP hQ hUP hUQ hPQ hz hiU hiP hiQ C linked
  have hUT : U ⊆ T := by
    intro x hx
    simp [hparts, hx]
  have hPT : P ⊆ T := by
    intro x hx
    simp [hparts, hx]
  have hQT : Q ⊆ T := by
    intro x hx
    simp [hparts, hx]
  have hzT : z ∈ T := by simp [hparts]
  have hzP : z ∉ P := fun h => hz (Finset.mem_union.mpr
    (Or.inl (Finset.mem_union.mpr (Or.inr h))))
  have hzQ : z ∉ Q := fun h => hz (Finset.mem_union.mpr (Or.inr h))
  have two_mem (A : Finset (Fin G.n)) (hA : A.card = 2) :
      ∃ x y, x ∈ A ∧ y ∈ A ∧ x ≠ y := by
    obtain ⟨x, y, hxy, hAeq⟩ := Finset.card_eq_two.mp hA
    exact ⟨x, y, by simp [hAeq], by simp [hAeq], hxy⟩
  have no_triple (x y w : Fin G.n) (hx : x ∈ T) (hy : y ∈ T) (hw : w ∈ T)
      (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
      (exy : ¬ G.graph.Adj x y) (exw : ¬ G.graph.Adj x w)
      (eyw : ¬ G.graph.Adj y w) : False := by
    let I : Finset (Fin G.n) := {x, y, w}
    have hIT : I ⊆ T := by
      intro v hv
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv | hv <;> rw [hv] <;> assumption
    have hiI : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
      intro s hs t ht hst
      change s ∈ I at hs
      change t ∈ I at ht
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht <;>
        rw [hs, ht] at hst ⊢
      all_goals first
        | exact (hst rfl).elim
        | assumption
        | exact fun e => exy e.symm
        | exact fun e => exw e.symm
        | exact fun e => eyw e.symm
    have hn₁ : x ∉ ({y, w} : Finset (Fin G.n)) := by simp [hxy, hxw]
    have hn₂ : y ∉ ({w} : Finset (Fin G.n)) := by simp [hyw]
    have hIcard : I.card = 3 := by
      change (insert x (insert y ({w} : Finset (Fin G.n)))).card = 3
      rw [Finset.card_insert_of_notMem hn₁, Finset.card_insert_of_notMem hn₂,
        Finset.card_singleton]
    have hbound := hstab I hIT hiI
    omega
  have touch (A : Finset (Fin G.n)) (hAT : A ⊆ T) (hA : A.card = 2)
      (hzA : z ∉ A) (hiA : G.graph.IsIndepSet (↑A : Set (Fin G.n))) :
      ∃ x ∈ A, G.graph.Adj z x := by
    by_contra h
    obtain ⟨x, y, hx, hy, hxy⟩ := two_mem A hA
    have hxz : x ≠ z := fun e => hzA (e ▸ hx)
    have hyz : y ≠ z := fun e => hzA (e ▸ hy)
    exact no_triple x y z (hAT hx) (hAT hy) hzT hxy hxz hyz
      (hiA hx hy hxy) (fun e => h ⟨x, hx, e.symm⟩) (fun e => h ⟨y, hy, e.symm⟩)
  have hedge : ∃ p ∈ P, ∃ q ∈ Q, G.graph.Adj p q := by
    by_contra h
    obtain ⟨p, p', hp, hp', hpp'⟩ := two_mem P hP
    obtain ⟨q, q', hq, hq', hqq'⟩ := two_mem Q hQ
    have hne (x : Fin G.n) (hx : x ∈ P) : x ≠ q := by
      intro e
      exact Finset.disjoint_left.mp hPQ hx (e.symm ▸ hq)
    exact no_triple p p' q (hPT hp) (hPT hp') (hQT hq) hpp' (hne p hp) (hne p' hp')
      (hiP hp hp' hpp') (fun e => h ⟨p, hp, q, hq, e⟩)
      (fun e => h ⟨p', hp', q, hq, e⟩)
  have hR : T \ (U ∪ P ∪ Q) = {z} := by
    ext x
    simp only [Finset.mem_sdiff, hparts, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hx | hx, hn⟩
      · exact (hn hx).elim
      · exact hx
    · intro hx
      subst x
      exact ⟨Or.inr rfl, by simpa only [Finset.mem_union] using hz⟩
  have hclique : ∀ x ∈ T \ (U ∪ P ∪ Q), ∀ y ∈ T \ (U ∪ P ∪ Q),
      x ≠ y → G.graph.Adj x y := by
    intro x hx y hy hne
    rw [hR] at hx hy
    exact (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
  have hadj : ∀ r ∈ T \ (U ∪ P ∪ Q),
      (∃ p ∈ P, G.graph.Adj r p) ∧ ∃ q ∈ Q, G.graph.Adj r q := by
    intro r hr
    rw [hR] at hr
    rw [Finset.mem_singleton.mp hr]
    exact ⟨touch P hPT hP hzP hiP, touch Q hQT hQ hzQ hiQ⟩
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  have exclusive (v w : Fin G.n) (hv : v ∉ T) (hw : w ∉ T)
      (hvw : ¬ Within G.graph (fun x => x ∉ T) v w)
      (hlv : linked v) (hlw : linked w) : False := by
    refine PaperFour.ThreeCutTwoLinkingComponentsClose.three_cut_two_linking_components_close
      G T U P Q a b c v w hcrit hk hcard ha hb hc hab hac hbc hUT hPT hQT
      hUne hUP hUQ hPQ hP hQ hiU hiP hiQ hclique hedge hadj hv hw hvw ?_ ?_
    · first
      | exact hlv
      | obtain ⟨X, Y, hX, hY, hXY, hXT, hYT, hconn⟩ := hlv
        refine ⟨X, Y, ?_, ?_, hXY, hXT, hYT, hconn⟩
        · intro x hx
          simpa [C] using hX hx
        · intro x hx
          simpa [C] using hY hx
    · first
      | exact hlw
      | obtain ⟨X, Y, hX, hY, hXY, hXT, hYT, hconn⟩ := hlw
        refine ⟨X, Y, ?_, ?_, hXY, hXT, hYT, hconn⟩
        · intro x hx
          simpa [C] using hX hx
        · intro x hx
          simpa [C] using hY hx
  have pack (x y w : Fin G.n)
      (hx : x ∈ ([a,b,c] : List (Fin G.n)))
      (hy : y ∈ ([a,b,c] : List (Fin G.n)))
      (hw : w ∈ ([a,b,c] : List (Fin G.n)))
      (hxy : ¬ Within G.graph (fun v => v ∉ T) x y)
      (hxw : ¬ Within G.graph (fun v => v ∉ T) x w)
      (hyw : ¬ Within G.graph (fun v => v ∉ T) y w)
      (hly : ¬ linked y) (hlw : ¬ linked w) :
      ∃ r : Fin 3 → Fin G.n,
        (∀ i : Fin 3, r i ∈ ([a,b,c] : List (Fin G.n))) ∧
        (∀ i j : Fin 3, i ≠ j → ¬ Within G.graph (fun v => v ∉ T) (r i) (r j)) ∧
        ¬ linked (r 1) ∧ ¬ linked (r 2) := by
    let r : Fin 3 → Fin G.n := fun i => if i = 0 then x else if i = 1 then y else w
    have hyx : ¬ Within G.graph (fun v => v ∉ T) y x := fun h => hxy h.reverse
    have hwx : ¬ Within G.graph (fun v => v ∉ T) w x := fun h => hxw h.reverse
    have hwy : ¬ Within G.graph (fun v => v ∉ T) w y := fun h => hyw h.reverse
    refine ⟨r, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact hw
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact (hij rfl).elim
        | exact hxy
        | exact hxw
        | exact hyx
        | exact hyw
        | exact hwx
        | exact hwy
    · exact hly
    · exact hlw
  have ma : a ∈ ([a,b,c] : List (Fin G.n)) := by simp
  have mb : b ∈ ([a,b,c] : List (Fin G.n)) := by simp
  have mc : c ∈ ([a,b,c] : List (Fin G.n)) := by simp
  by_cases hlb : linked b
  · exact pack b a c mb ma mc (fun h => hab h.reverse) hbc hac
      (fun h => exclusive a b ha hb hab h hlb) (exclusive b c hb hc hbc hlb)
  · by_cases hlc : linked c
    · exact pack c a b mc ma mb (fun h => hac h.reverse) (fun h => hbc h.reverse)
        hab (fun h => exclusive a c ha hc hac h hlc) hlb
    · exact pack a b c ma mb mc hab hac hbc hlb hlc

end PaperFour.ThreeCutSquareFixedMatchingTwoUnlinkedSides

#print axioms PaperFour.ThreeCutSquareFixedMatchingTwoUnlinkedSides.three_cut_square_fixed_matching_two_unlinked_sides
