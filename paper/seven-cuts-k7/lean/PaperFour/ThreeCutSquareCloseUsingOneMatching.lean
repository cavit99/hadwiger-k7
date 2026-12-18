import PaperFour.ThreeCutSquareFixedMatchingTwoUnlinkedSides
import PaperFour.ThreeCutRepresentativeCoverage
import PaperFour.ThreeCutRetainedTwoBlocks
import PaperFour.FourPinRimQuotientFourPalette
import PaperFour.SideComponent
import PaperFour.AllGlue

namespace PaperFour.ThreeCutSquareCloseUsingOneMatching
open C21 C21.Graph Finset
open scoped Classical
theorem three_cut_square_close_using_one_matching : ∀ (G : Graph) (T U : Finset (Fin G.n)) (a b c x₀ x₁ x₂ x₃ z : Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → a ∉ T → b ∉ T → c ∉ T → ¬ Within G.graph (fun w => w ∉ T) a b → ¬ Within G.graph (fun w => w ∉ T) a c → ¬ Within G.graph (fun w => w ∉ T) b c → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → [x₀,x₁,x₂,x₃].Nodup → G.graphᶜ.Adj x₀ x₁ → G.graphᶜ.Adj x₁ x₂ → G.graphᶜ.Adj x₂ x₃ → G.graphᶜ.Adj x₃ x₀ → let P : Finset (Fin G.n) := {x₀,x₁}; let Q : Finset (Fin G.n) := {x₂,x₃}; T = U ∪ P ∪ Q ∪ {z} → U.card = 2 → Disjoint U (P ∪ Q) → z ∉ U ∪ P ∪ Q → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → let C := fun (v : Fin G.n) => (univ : Finset (Fin G.n)).filter (fun x => Within G.graph (fun w => w ∉ T) v x); let linked := fun (v : Fin G.n) => ∃ X Y : Finset (Fin G.n), X ⊆ C v ∪ T ∧ Y ⊆ C v ∪ T ∧ Disjoint X Y ∧ X ∩ T = P ∧ Y ∩ T = Q ∧ (∀ S ∈ [X,Y], ∀ x ∈ S, ∀ y ∈ S, Within G.graph (fun w => w ∈ S) x y); (∀ v ∈ ([a,b,c] : List (Fin G.n)), ¬ linked v → ∃ (r : Fin 4 → Fin G.n) (H : SimpleGraph (Fin G.n)), Function.Injective r ∧ P = {r 0,r 2} ∧ Q = {r 1,r 3} ∧ (∀ i : Fin 4, H.Adj (r i) (r (i + 1))) ∧ (∀ x ∈ C v, ∀ y ∈ C v, G.graph.Adj x y → H.Adj x y) ∧ (∀ x ∈ C v, ∀ i : Fin 4, G.graph.Adj x (r i) → H.Adj x (r i)) ∧ (∀ (I : Finset (Fin 4)) (J : SimpleGraph (Sum (↥(C v)) (↥I))), Nonempty (C21.Model J H) → ∃ h : Sum (↥(C v)) (↥I) → Fin 4, ∀ x y : Sum (↥(C v)) (↥I), J.Adj x y → h x ≠ h y)) → False := by
  classical
  intro G T U a b c x₀ x₁ x₂ x₃ z hc hk hTc ha hb hc' hab hac hbc hα hn
    h01 h12 h23 h30 P Q hT hUc hUR hz hUi C linked hdisks
  have h01' : x₀ ≠ x₁ ∧ ¬ G.graph.Adj x₀ x₁ := h01
  have h12' : x₁ ≠ x₂ ∧ ¬ G.graph.Adj x₁ x₂ := h12
  have h23' : x₂ ≠ x₃ ∧ ¬ G.graph.Adj x₂ x₃ := h23
  have hind (s t : Fin G.n) (hst : ¬ G.graph.Adj s t) :
      G.graph.IsIndepSet (↑({s,t} : Finset (Fin G.n)) : Set (Fin G.n)) := by
    intro u hu v hv huv
    change u ∈ ({s,t} : Finset (Fin G.n)) at hu
    change v ∈ ({s,t} : Finset (Fin G.n)) at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> subst u <;> subst v
    · exact (huv rfl).elim
    · exact hst
    · exact fun e => hst e.symm
    · exact (huv rfl).elim
  have hUP : Disjoint U P := Finset.disjoint_left.mpr
    (fun _ hu hp => Finset.disjoint_left.mp hUR hu (Finset.mem_union_left Q hp))
  have hUQ : Disjoint U Q := Finset.disjoint_left.mpr
    (fun _ hu hq => Finset.disjoint_left.mp hUR hu (Finset.mem_union_right P hq))
  have hPQ : Disjoint P Q := by
    simp [List.nodup_cons, not_or] at hn
    refine Finset.disjoint_left.mpr ?_
    intro y hp hq
    simp only [P, Q, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with hp | hp <;> subst y <;> tauto
  obtain ⟨w, hw, hwsep, hw₁, hw₂⟩ :=
    ThreeCutSquareFixedMatchingTwoUnlinkedSides.three_cut_square_fixed_matching_two_unlinked_sides
      G T U P Q a b c z hc hk hTc ha hb hc' hab hac hbc hα hT hUc
      (Finset.card_pair h01'.1) (Finset.card_pair h23'.1)
      hUP hUQ hPQ hz hUi (hind _ _ h01'.2) (hind _ _ h23'.2)
  have hwout (i : Fin 3) : w i ∉ T := by
    have hi := hw i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h
    · simpa only [h] using ha
    · simpa only [h] using hb
    · simpa only [h] using hc'
  have hC (v x : Fin G.n) : x ∈ C v ↔ Within G.graph (fun t => t ∉ T) v x := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨hcover, _⟩ :=
    ThreeCutRepresentativeCoverage.three_cut_representative_coverage
      G T w hc hk hTc hwout hwsep
  let D : Finset (Fin G.n) := {x₁,x₂}
  have hDR : D ⊆ P ∪ Q := by
    intro y hy
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy | hy
    · rw [hy]
      simp [P]
    · rw [hy]
      simp [Q]
  have hUT : U ⊆ T := by
    intro y hy
    rw [hT]
    simp [hy]
  have hRT : P ∪ Q ⊆ T := by
    intro y hy
    rw [hT]
    simp only [Finset.mem_union] at hy ⊢
    tauto
  have hzT : z ∈ T := by rw [hT]; simp
  have hzU : z ∉ U := fun h => hz (by simp [h])
  have hzD : z ∉ D := by
    intro h
    have hh := hDR h
    simp only [Finset.mem_union] at hh
    apply hz
    simp only [Finset.mem_union]
    tauto
  have hUD : Disjoint U D := Finset.disjoint_left.mpr
    (fun _ hu hd => Finset.disjoint_left.mp hUR hu (hDR hd))
  have hx₁D : x₁ ∈ D := by simp [D]
  have hx₂D : x₂ ∈ D := by simp [D]
  have hx₁T := hRT (hDR hx₁D)
  have hx₂T := hRT (hDR hx₂D)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  obtain ⟨f, hf, hfU, hfD⟩ :=
    ThreeCutRetainedTwoBlocks.three_cut_retained_two_blocks G T U D
      (w 0) (w 1) (w 2) hc hk hTc (hwout 0) (hwout 1) (hwout 2)
      (hwsep 0 1 (by decide)) (hwsep 0 2 (by decide)) (hwsep 1 2 (by decide))
      hUT (fun _ hy => hRT (hDR hy)) ⟨u, hu⟩ ⟨x₁, hx₁D⟩ hUD hUi
      (hind _ _ h12'.2)
  have hfT (x : Fin G.n) (hx : x ∈ T) (y : Fin G.n) (hy : y ∈ T)
      (e : G.graph.Adj x y) : f x ≠ f y :=
    hf x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) e
  have hf12 : f x₁ = f x₂ := (hfD x₁ hx₁D x₂ hx₂T).2 hx₂D
  have hfuz : f u ≠ f z := fun e => hzU ((hfU u hu z hzT).1 e)
  let K := ((univ : Finset (Fin 6)).erase (f u)).erase (f z)
  have hK : K.card = 4 := by
    have hz' : f z ∈ (univ : Finset (Fin 6)).erase (f u) :=
      Finset.mem_erase.mpr ⟨hfuz.symm, Finset.mem_univ _⟩
    change (((univ : Finset (Fin 6)).erase (f u)).erase (f z)).card = 4
    rw [Finset.card_erase_of_mem hz', Finset.card_erase_of_mem (Finset.mem_univ (f u))] <;>
      decide
  have hx₁K : f x₁ ∈ K :=
    Finset.mem_erase.mpr
      ⟨fun e => hzD ((hfD x₁ hx₁D z hzT).1 e),
        Finset.mem_erase.mpr
          ⟨fun e => Finset.disjoint_left.mp hUD ((hfU u hu x₁ hx₁T).1 e.symm) hx₁D,
            Finset.mem_univ _⟩⟩
  have hx₂K : f x₂ ∈ K := by rwa [← hf12]
  have hside (v : Fin G.n) (hv : v ∈ [a,b,c]) (hnot : ¬ linked v) :
      ∃ g : Fin G.n → Fin 6,
        (∀ x, x ∈ T ∨ Within G.graph (fun t => t ∉ T) v x →
          ∀ y, y ∈ T ∨ Within G.graph (fun t => t ∉ T) v y →
            G.graph.Adj x y → g x ≠ g y) ∧
        ∀ x ∈ T, ∀ y ∈ T, g x = g y ↔ f x = f y := by
    obtain ⟨r, H, hri, hrP, hrQ, hrim, hinside, hcross, hminor⟩ := hdisks v hv hnot
    have hrT (i : Fin 4) : r i ∈ T := by
      fin_cases i
      · exact hRT (Finset.mem_union_left Q (by rw [hrP]; simp))
      · exact hRT (Finset.mem_union_right P (by rw [hrQ]; simp))
      · exact hRT (Finset.mem_union_left Q (by rw [hrP]; simp))
      · exact hRT (Finset.mem_union_right P (by rw [hrQ]; simp))
    have hrout (i : Fin 4) : r i ∉ C v :=
      fun hi => ((hC v (r i)).1 hi).finish (hrT i)
    let S := (image r univ).filter (fun y => f y ∈ K)
    have hRim (y : Fin G.n) (hy : y ∈ P ∪ Q) : y ∈ image r univ := by
      rw [hrP, hrQ] at hy
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with (he | he) | (he | he)
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, he.symm⟩
      · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, he.symm⟩
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, he.symm⟩
      · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, he.symm⟩
    have hx₁S : x₁ ∈ S := Finset.mem_filter.mpr ⟨hRim _ (hDR hx₁D), hx₁K⟩
    have hx₂S : x₂ ∈ S := Finset.mem_filter.mpr ⟨hRim _ (hDR hx₂D), hx₂K⟩
    have hconsec : ∃ i : Fin 4,
        r i ∈ S ∧ r (i + 1) ∈ S ∧ f (r i) = f (r (i + 1)) := by
      have h₁ : x₁ ∈ ({r 0,r 2} : Finset (Fin G.n)) := by
        rw [← hrP]
        simp [P]
      have h₂ : x₂ ∈ ({r 1,r 3} : Finset (Fin G.n)) := by
        rw [← hrQ]
        simp [Q]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · refine ⟨0, ?_⟩
        change r 0 ∈ S ∧ r 1 ∈ S ∧ f (r 0) = f (r 1)
        rw [← h₁, ← h₂]
        exact ⟨hx₁S, hx₂S, hf12⟩
      · refine ⟨3, ?_⟩
        change r 3 ∈ S ∧ r 0 ∈ S ∧ f (r 3) = f (r 0)
        rw [← h₁, ← h₂]
        exact ⟨hx₂S, hx₁S, hf12.symm⟩
      · refine ⟨1, ?_⟩
        change r 1 ∈ S ∧ r 2 ∈ S ∧ f (r 1) = f (r 2)
        rw [← h₁, ← h₂]
        exact ⟨hx₂S, hx₁S, hf12.symm⟩
      · refine ⟨2, ?_⟩
        change r 2 ∈ S ∧ r 3 ∈ S ∧ f (r 2) = f (r 3)
        rw [← h₁, ← h₂]
        exact ⟨hx₁S, hx₂S, hf12⟩
    obtain ⟨l, hlK, hlproper, hlrim⟩ :=
      FourPinRimQuotientFourPalette.four_pin_rim_quotient_four_palette
        G (C v) r H hri hrout hrim hinside hcross hminor S K f
        (fun _ hy => (Finset.mem_filter.mp hy).1) hK
        (fun _ hy => (Finset.mem_filter.mp hy).2) (Or.inr hconsec)
    let g := fun x : Fin G.n => if x ∈ T then f x else l x
    have hgT (x : Fin G.n) (hx : x ∈ T) : g x = f x := if_pos hx
    have hgC (x : Fin G.n) (hx : x ∈ C v) : g x = l x :=
      if_neg ((hC v x).1 hx).finish
    have hmixed (x : Fin G.n) (hx : x ∈ C v) (y : Fin G.n) (hy : y ∈ T)
        (e : G.graph.Adj x y) : g x ≠ g y := by
      rw [hgC x hx, hgT y hy]
      intro he
      have hyK : f y ∈ K := he ▸ hlK x hx
      have hyU : y ∉ U := by
        intro hyU
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hyK).2).1
          ((hfU u hu y hy).2 hyU).symm
      have hyz : y ≠ z := by
        intro hyz
        exact (Finset.mem_erase.mp hyK).1 (congrArg f hyz)
      have hyR : y ∈ P ∪ Q := by
        rw [hT] at hy
        simp only [Finset.mem_union, Finset.mem_singleton] at hy ⊢
        tauto
      exact hlrim x hx y (Finset.mem_filter.mpr ⟨hRim y hyR, hyK⟩) e he
    refine ⟨g, ?_, ?_⟩
    · intro x hx y hy e
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hgT x hx, hgT y hy]
        exact hfT x hx y hy e
      · exact (hmixed y ((hC v y).2 hy) x hx e.symm).symm
      · exact hmixed x ((hC v x).2 hx) y hy e
      · have hxC := (hC v x).2 hx
        have hyC := (hC v y).2 hy
        rw [hgC x hxC, hgC y hyC]
        exact hlproper x hxC y hyC e
    · intro x hx y hy
      rw [hgT x hx, hgT y hy]
  have hlocal (i : Fin 3) :
      ∃ g : Fin G.n → Fin 6,
        (∀ x, x ∈ T ∨ Within G.graph (fun t => t ∉ T) (w i) x →
          ∀ y, y ∈ T ∨ Within G.graph (fun t => t ∉ T) (w i) y →
            G.graph.Adj x y → g x ≠ g y) ∧
        ∀ x ∈ T, ∀ y ∈ T, g x = g y ↔ f x = f y := by
    fin_cases i
    · refine ⟨f, ?_, ?_⟩
      · intro x hx y hy e
        exact hf x (Finset.mem_union.mpr (hx.elim Or.inr
          (fun p => Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p⟩))))
          y (Finset.mem_union.mpr (hy.elim Or.inr
            (fun p => Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p⟩)))) e
      · intro x hx y hy
        rfl
    · exact hside (w 1) (hw 1) hw₁
    · exact hside (w 2) (hw 2) hw₂
  have hcolor : G.graph.Colorable 6 := by
    apply AllGlue.component_glue G T f hfT
    intro v hv
    obtain ⟨i, hi⟩ := (hcover v).1 hv
    have p : Within G.graph (fun t => t ∉ T) (w i) v :=
      (Finset.mem_filter.mp hi).2
    obtain ⟨g, hg, hgT⟩ := hlocal i
    refine ⟨g, ?_, hgT⟩
    intro x hx y hy e
    exact hg x (hx.imp id (fun q => p.trans q))
      y (hy.imp id (fun q => p.trans q)) e
  first
  | exact hc.1 hcolor
  | exact hc.not_colorable hcolor
  | unfold SevenColour.CriticalAt at hc; tauto

end PaperFour.ThreeCutSquareCloseUsingOneMatching

#print axioms PaperFour.ThreeCutSquareCloseUsingOneMatching.three_cut_square_close_using_one_matching
