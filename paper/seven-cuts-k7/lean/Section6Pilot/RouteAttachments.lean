import PaperFour.CriticalSixRoutedTwoSetsFromLiterature
import Section6Pilot.HubPadding

/-! Two adjacent sets, from the four external inputs of the routing lemma.
A is the producing side; all request witnesses are in the family on B. -/
namespace Section6Pilot.Route
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Family
open scoped Classical

abbrev K33 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val)

abbrev planar (Z : Type) (J : SimpleGraph Z) :=
  ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) J ∧ ¬ C21.IsMinor K33 J

abbrev cone {n : Nat} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  SimpleGraph.fromRel (fun x y : Option (Fin n) =>
    (∃ u v : Fin n, x = some u ∧ y = some v ∧ H.Adj u v) ∨ (x = none ∧ ∃ u ∈ S, y = some u))

/-- Exact external premises of critical_six_routed_two_sets_from_literature,
in the same order; in particular the planar edge bound is separate from 4CT. -/
structure Literature (G : Graph) : Prop where
  web : ∀ (U : Finset (Fin G.n)) (J : SimpleGraph (Fin G.n)) (r : Fin 4 → Fin G.n), Function.Injective r
    → (∀ i : Fin 4, r i ∈ U) → (∀ x y : Fin G.n, J.Adj x y → x ∈ U ∧ y ∈ U) → ¬ (∃ X Y : Finset (Fin
    G.n), X ⊆ U ∧ Y ⊆ U ∧ Disjoint X Y ∧ r 0 ∈ X ∧ r 2 ∈ X ∧ r 1 ∈ Y ∧ r 3 ∈ Y ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z,
    ∀ y ∈ Z, Within J (fun z => z ∈ Z) x y)) → ∃ (V : Finset (Fin G.n)) (H K : SimpleGraph (Fin G.n)) (P
    : Finset (Fin G.n) → Finset (Fin G.n)), (univ : Finset (Fin 4)).image r ⊆ V ∧ V ⊆ U ∧ (∀ i : Fin 4,
    H.Adj (r i) (r (i + 1))) ∧ planar (Option (Fin G.n)) (cone H ((univ : Finset (Fin 4)).image r)) ∧ (∀
    x y : Fin G.n, J.Adj x y → K.Adj x y) ∧ (∀ F ∈ V.powersetCard 3, P F ⊆ U \ V) ∧ (∀ F ∈
    V.powersetCard 3, ∀ D ∈ V.powersetCard 3, F ≠ D → Disjoint (P F) (P D)) ∧ (∀ x ∈ U \ V, ∃ F ∈
    V.powersetCard 3, x ∈ P F) ∧ (∀ x y : Fin G.n, K.Adj x y → (x ∈ V ∧ y ∈ V ∧ H.Adj x y) ∨ ∃ F ∈
    V.powersetCard 3, (x ∈ P F ∧ y ∈ P F ∪ F) ∨ (y ∈ P F ∧ x ∈ P F ∪ F))
  euler : ∀ (V : Finset (Fin G.n)) (J : SimpleGraph (Option (↥V))), 3 ≤ V.card + 1 → planar (Option
    (↥V)) J → J.edgeFinset.card + 6 ≤ 3 * (V.card + 1)
  four : ∀ (V : Type) [Fintype V] (J : SimpleGraph V), planar V J → ∃ c : V → Fin 4, ∀ x y : V, J.Adj x
    y → c x ≠ c y
  rst : ∀ (U : Finset (Fin G.n)) (J : SimpleGraph (Fin G.n)) (r : Fin 3 → Fin G.n),
    Function.Injective r →
    let D := (univ : Finset (Fin 3)).image r
    D ⊆ U → (∀ x y : Fin G.n, J.Adj x y → x ∈ U ∧ y ∈ U) →
    (∀ P Q : Finset (Fin G.n), P ∪ Q = U → D ⊆ P →
      (∀ x ∈ Q \ P, ∀ y ∈ P \ Q, ¬ J.Adj x y) →
      ((Q \ P).Nonempty → 3 ≤ (P ∩ Q).card) ∧
      (4 ≤ P.card → 2 ≤ (Q \ P).card → 4 ≤ (P ∩ Q).card)) →
    let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun x y : Fin G.n =>
      J.Adj x y ∨ ∃ i : Fin 3, x = r i ∧ y = r (i + 1))
    ¬ planar (Option (Fin G.n)) (cone H D) →
    ∃ X Y : Finset (Fin G.n), X ⊆ U \ D ∧ Y ⊆ U \ D ∧ X.Nonempty ∧ Y.Nonempty ∧
      Disjoint X Y ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z, ∀ y ∈ Z, Within J (fun z => z ∈ Z) x y) ∧
      (∀ d ∈ D, (∃ x ∈ X, J.Adj d x) ∧ (∃ y ∈ Y, J.Adj d y))

variable {G : Graph} {T A B : Finset (Fin G.n)}

def Eligible (G : Graph) {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (D : Labels) : Prop :=
  D.card = 3 ∧ ∃ c : Fin 7 → Bool, ∀ i ∉ D, ∀ j ∉ D, G.graph.Adj (t i) (t j) → c i ≠ c j

/-- The stable split test in rules.py, including an empty part. -/
theorem eligible_of_split (t : Fin 7 ≃ ↥T) (W S : Labels) (hw : W.card = 4)
    (ha : Stable G t S) (hb : Stable G t (W \ S)) :
    Eligible G t (univ \ W) := by
  refine ⟨by rw [card_sdiff_of_subset (subset_univ _), hw]; simp,
    fun i => decide (i ∈ S), ?_⟩
  intro i hi j hj e eq
  simp only [mem_sdiff, mem_univ, true_and, not_not] at hi hj
  have same : i ∈ S ↔ j ∈ S := by simpa using eq
  by_cases h : i ∈ S
  · exact ha i h j (same.mp h) e
  · exact hb i (mem_sdiff.mpr ⟨hi,h⟩) j (mem_sdiff.mpr ⟨hj,mt same.mpr h⟩) e

/-- Contacts are from terminal bags, not necessarily from the roots.
Only the four remaining labels are guaranteed to have singleton bags. -/
def Realizes {t : Fin 7 ≃ ↥T} (r : Routed G t A) (D : Labels) : Prop :=
  (∀ i ∉ D, r.M i = {(t i).val}) ∧
  (∀ i ∈ D, Touch G (r.M i) r.H ∧ Touch G (r.M i) r.L) ∧
  (∀ i ∉ D, Touch G (r.M i) r.H ∨ Touch G (r.M i) r.L)

variable (t : Fin 7 ≃ ↥T) (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : B.Nonempty)

include lit crit sep cut ha hb in
theorem routed (D : Labels) (hd : Eligible G t D) :
    ∃ r : Routed G t A, Realizes r D := by
  obtain ⟨size,c,hc⟩ := hd
  have hT : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  obtain ⟨b,hb'⟩ := hb
  have hcut : PaperFour.Cut G T := by
    refine ⟨A,card_pos.mp (by omega),disjoint_left.mpr (fun x hx ht => ((cut x).mp ht).1 hx),
      ?_, b, fun h => disjoint_left.mp sep.1 h hb', fun h => ((cut b).mp h).2 hb'⟩
    intro x hx
    obtain ⟨hxa,y,hy,e⟩ := PaperFour.Bundle.boundary_mem_iff.mp hx
    exact (cut x).mpr ⟨hxa, fun h => sep.2 y hy x h e⟩
  let f := fun i => (t i).val
  have inj : Function.Injective f := fun _ _ h => t.injective (Subtype.ext h)
  let Q := D.image f
  have qt : Q ⊆ T := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (t i).property
  have qsize : Q.card = 3 := (card_image_of_injective D inj).trans size
  have rest (i : Fin 7) (hi : i ∉ D) : f i ∈ T \ Q := by
    refine mem_sdiff.mpr ⟨(t i).property, ?_⟩
    intro h
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    exact hi (inj e ▸ hj)
  let p := fun x => if hx : x ∈ T then c (t.symm ⟨x,hx⟩) else false
  have hp : ∀ x ∈ T \ Q, ∀ y ∈ T \ Q, G.graph.Adj x y → p x ≠ p y := by
    intro x hx y hy e
    obtain ⟨hx,nx⟩ := mem_sdiff.mp hx
    obtain ⟨hy,ny⟩ := mem_sdiff.mp hy
    dsimp only [p]
    rw [dite_eq_left hx, dite_eq_left hy]
    have out (z) (hz : z ∈ T) (nz : z ∉ Q) : t.symm ⟨z,hz⟩ ∉ D := by
      intro m
      exact nz (mem_image.mpr ⟨_,m,by simp [f]⟩)
    exact hc _ (out x hx nx) _ (out y hy ny) (by simpa using e)
  obtain ⟨H,L,M,hH,hL,_,_,dis,cH,cL,edge,bags,pairs,both,either⟩ :=
    PaperFour.CriticalSixRoutedTwoSetsFromLiterature.critical_six_routed_two_sets_from_literature
      G T A B Q p crit (PaperFour.SmallCutOrder.cut_connected G T crit hcut) hT sep ha ⟨b,hb'⟩
      cut qt qsize hp lit.web lit.euler lit.four lit.rst
  have bag (i) := bags (f i) (t i).property
  refine ⟨⟨fun i => M (f i),H,L,fun i => ⟨(bag i).1,(bag i).2.1⟩,
    fun i j ne => pairs _ (t i).property _ (t j).property (fun e => ne (inj e)),
    fun i => (bag i).2.2.2.1,hH,hL,dis,fun i => (bag i).2.2.2.2,cH,cL,edge⟩,
    fun i hi => (bag i).2.2.1 (rest i hi),
    fun i hi => both _ (mem_image_of_mem f hi),fun i hi => either _ (rest i hi)⟩

theorem remaining {D : Labels} (hd : Eligible G t D) : (univ \ D).Nonempty := by
  apply card_pos.mp
  rw [card_sdiff_of_subset (subset_univ _), hd.1]
  simp

include lit crit sep cut ha hb in
/-- Direct projection to the existing requests-only interface. -/
theorem attachments_from_literature (D : Labels) (hd : Eligible G t D) :
    ∃ I ⊆ univ \ D, (univ \ D).min' (remaining t hd) ∈ I ∧
      Requests G t B (D ∪ I) (univ \ I) := by
  obtain ⟨r,_,both,either⟩ := routed t lit crit sep cut ha hb D hd
  obtain ⟨I,sub,least,req⟩ := Hub.attachments t crit sep cut hb r (univ \ D) (remaining t hd)
    (fun i hi => both i (by simpa using hi)) (fun i hi => either i (mem_sdiff.mp hi).2)
  have h : (univ : Labels) \ (univ \ D) = D := by ext; simp
  rw [h] at req
  exact ⟨I,sub,least,req⟩

/-- A selector carries the actual oriented model and contacts. The chosen
neighbourhoods need only be subsets of its true neighbourhoods. -/
structure Selection (G : Graph) {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T)
    (A B : Finset (Fin G.n)) (D : Labels) where
  model : Routed G t A
  I : Labels
  sub : I ⊆ univ \ D
  least : ∀ h : (univ \ D).Nonempty, (univ \ D).min' h ∈ I
  fixed : ∀ i ∉ D, model.M i = {(t i).val}
  left : ∀ i ∈ D ∪ I, Touch G (model.M i) model.H
  right : ∀ i ∈ univ \ I, Touch G (model.M i) model.L
  requests : Requests G t B (D ∪ I) (univ \ I)

include crit sep cut hb in
/-- Strengthen Hub.attachments by retaining the orientation it hides.
Use the same Hub.supports step on precisely the displayed contacts. -/
theorem select_model {D : Labels} (hw : (univ \ D).Nonempty)
    (r : Routed G t A) (hr : Realizes r D) : Nonempty (Selection G t A B D) := by
  let m := (univ \ D).min' hw
  have hm : m ∉ D := (mem_sdiff.mp (min'_mem _ hw)).2
  obtain ⟨s,⟨fixed,both,either⟩,first⟩ :
      ∃ s : Routed G t A, Realizes s D ∧ Touch G (s.M m) s.H := by
    rcases hr.2.2 m hm with h | h
    · exact ⟨r,hr,h⟩
    · exact ⟨r.flip,⟨hr.1,fun i hi => (hr.2.1 i hi).symm,fun i hi => (hr.2.2 i hi).symm⟩,h⟩
  let I := (univ \ D).filter fun i => Touch G (s.M i) s.H
  have left : ∀ i ∈ D ∪ I, Touch G (s.M i) s.H := by
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (both i h).1) (fun h => (mem_filter.mp h).2)
  have right : ∀ i ∈ univ \ I, Touch G (s.M i) s.L := by
    intro i hi
    by_cases h : i ∈ D
    · exact (both i h).2
    · exact (either i h).resolve_left fun e => (mem_sdiff.mp hi).2
        (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,e⟩)
  exact ⟨⟨s,I,filter_subset _ _,fun _ => mem_filter.mpr ⟨min'_mem _ hw,first⟩,fixed,left,right,
    Hub.supports t crit sep cut hb s _ _ left right⟩⟩

include lit crit sep cut ha hb in
theorem selection (D : Labels) (hd : Eligible G t D) : Nonempty (Selection G t A B D) := by
  obtain ⟨r,hr⟩ := routed t lit crit sep cut ha hb D hd
  exact select_model t crit sep cut hb (remaining t hd) r hr

include lit crit sep cut ha in
/-- One simultaneous choice for all eligible triples and both sides.
The two indices in a joint exclusion can be different triples. -/
theorem both_sides (hb₂ : 2 ≤ B.card) :
    Nonempty ((D : Labels) → Eligible G t D →
      Selection G t A B D × Selection G t B A D) := by
  have rev : G.Separated B A :=
    ⟨sep.1.symm,fun x hx y hy e => sep.2 y hy x hx e.symm⟩
  have revcut : ∀ x, x ∈ T ↔ x ∉ B ∧ x ∉ A := fun x => (cut x).trans and_comm
  exact ⟨fun D hd =>
    (Classical.choice (selection t lit crit sep cut ha (card_pos.mp (by omega)) D hd),
     Classical.choice (selection t lit crit rev revcut hb₂ (card_pos.mp (by omega)) D hd))⟩

/-- Direct padded witness for a request to the stored selector.
The member can be chosen before its blocks are ordered. -/
theorem Selection.slots {t : Fin 7 ≃ ↥T} {D : Labels} (s : Selection G t A B D)
    (P Q : Labels) (hp : P ⊆ D ∪ s.I) (hq : Q ⊆ univ \ s.I)
    (dis : Disjoint P Q) (sp : Stable G t P) (sq : Stable G t Q) :
    ∃ p ∈ family G t B, ∀ l : List Labels, l.Nodup → l.toFinset = p →
      ∃ i j : Fin 6, i ≠ j ∧ padded l i ∩ (D ∪ s.I) = P ∧ padded l j ∩ (univ \ s.I) = Q := by
  obtain ⟨p,hm,h⟩ := s.requests P Q hp hq dis sp sq
  exact ⟨p,hm,fun l hn e => padded_pair l hn (e.symm ▸ h)⟩

#print axioms Selection.slots
#print axioms eligible_of_split
#print axioms routed
#print axioms attachments_from_literature
#print axioms select_model
#print axioms selection
#check both_sides
#print axioms both_sides
end Section6Pilot.Route
