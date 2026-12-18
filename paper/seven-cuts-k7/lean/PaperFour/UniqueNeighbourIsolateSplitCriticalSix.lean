import PaperFour.UniqueNeighbourUnmarkedFrameFromForbiddenIsolateSplits
import PaperFour.UniqueNeighbourContactByTemporarySpareSwitch
import PaperFour.UniqueNeighbourOppositePrescription
import PaperFour.UniqueNeighbourFinishFromPrescriptions
import PaperFour.SwitchOne
import PaperFour.ReachBlock

namespace PaperFour.UniqueNeighbourIsolateSplitCriticalSix
open C21 C21.Graph Finset
open scoped Classical
theorem unique_neighbour_isolate_split_critical_six : ∀ (G : Graph) (T A B U : Finset (Fin G.n)) (p q x y : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let V : Finset (Fin G.n) := {p,q,x}; let W : Finset (Fin G.n) := {p,q,x,y}; let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → B.Nonempty → [p,q,x,y].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → G.graph.Adj x y → (∀ a ∈ W, ∀ b ∈ W, G.graph.Adj a b → ({a,b} : Finset (Fin G.n)) = {x,y}) → proper f → (∀ u ∈ U, f u = 0) → (∀ v ∈ V, f v = 1) → f y = 2 → ∃ r ∈ ({p,q} : Finset (Fin G.n)), ∃ d : Fin G.n → Fin 6, proper d ∧ (∀ u ∈ U, d u = 0) ∧ d y = 2 ∧ (∀ v ∈ V.erase r, d v = 1) ∧ d r ∈ ({3,4,5} : Finset (Fin 6)) := by
  classical
  intro G T A B U p q x y f
  dsimp only
  intro hcrit hconn hsep hT hA hB hnd hTU hUW hU hi hxy _hW hf hfU hfV hfy
  by_contra hno
  obtain ⟨g, hg, hgU, hgV, hgy, hlinks, htriple⟩ :=
    UniqueNeighbourUnmarkedFrameFromForbiddenIsolateSplits.unique_neighbour_unmarked_frame_from_forbidden_isolate_splits
      G T A B U p q x y f hcrit hsep hT hA hnd hTU hUW hU hi hf hfU hfV hfy hno
  let D := A ∪ T
  let W : Finset (Fin G.n) := {p, q, x, y}
  let P : Fin G.n → Prop := fun w => w ∈ D ∧ (g w = 1 ∨ g w = 3)
  let C := D.filter (fun w => Within G.graph P p w)
  let Q : Fin G.n → Prop := fun w => w ∈ D \ C ∧ (g w = 2 ∨ g w = 3)
  let R := (D \ C).filter (fun w => Within G.graph Q y w)
  have hWT : W ⊆ T := by
    intro w hw
    rw [hTU]
    exact Finset.mem_union.mpr (Or.inr hw)
  have hpT : p ∈ T := hWT (by simp [W])
  have hqT : q ∈ T := hWT (by simp [W])
  have hxT : x ∈ T := hWT (by simp [W])
  have hyT : y ∈ T := hWT (by simp [W])
  have hpD : p ∈ D := Finset.mem_union.mpr (Or.inr hpT)
  have hqD : q ∈ D := Finset.mem_union.mpr (Or.inr hqT)
  have hxD : x ∈ D := Finset.mem_union.mpr (Or.inr hxT)
  have hyD : y ∈ D := Finset.mem_union.mpr (Or.inr hyT)
  have hgP : g p = 1 := hgV p (by simp)
  have hgQ : g q = 1 := hgV q (by simp)
  have hgX : g x = 1 := hgV x (by simp)
  have hcases : ∀ w ∈ T, w ∈ U ∨ w = p ∨ w = q ∨ w = x ∨ w = y := by
    intro w hw
    rw [hTU] at hw
    simpa only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] using hw
  have hC : ∀ w, w ∈ C ↔ Within G.graph P p w := by
    intro w
    simp only [C, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.finish.1, h⟩⟩
  have hR : ∀ w, w ∈ R ↔ Within G.graph Q y w := by
    intro w
    simp only [R, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.finish.1, h⟩⟩
  have hCP : ∀ w ∈ C, P w := fun w hw => ((hC w).1 hw).finish
  have hRQ : ∀ w ∈ R, Q w := fun w hw => ((hR w).1 hw).finish
  have hRout : ∀ w ∈ R, w ∉ C :=
    fun w hw => (Finset.mem_sdiff.mp (hRQ w hw).1).2
  have hpqLink : Within G.graph P p q := (hlinks 3 (by decide)).1
  have hxpNo : ¬ Within G.graph P x p := (hlinks 3 (by decide)).2
  have hpC : p ∈ C := (hC p).2 (.refl ⟨hpD, Or.inl hgP⟩)
  have hqC : q ∈ C := (hC q).2 hpqLink
  have hxC : x ∉ C := fun hw => hxpNo (((hC x).1 hw).reverse)
  have hy13 : ¬ (g y = 1 ∨ g y = 3) := by
    rw [hgy]
    decide
  have hyC : y ∉ C := fun hw => hy13 (hCP y hw).2
  have hyR : y ∈ R :=
    (hR y).2 (.refl ⟨Finset.mem_sdiff.mpr ⟨hyD, hyC⟩, Or.inl hgy⟩)
  have hCRD : C ∪ R ⊆ D := by
    intro w hw
    rcases Finset.mem_union.mp hw with hc | hr
    · exact (hCP w hc).1
    · exact (Finset.mem_sdiff.mp (hRQ w hr).1).1
  have hCR : Disjoint C R := by
    apply Finset.disjoint_left.mpr
    intro w hc hr
    exact hRout w hr hc
  have hCT : C ∩ T = {p, q} := by
    ext w
    constructor
    · intro hw
      obtain ⟨hc, ht⟩ := Finset.mem_inter.mp hw
      rcases hcases w ht with hu | hp | hq | hx | hy
      · have hcol := (hCP w hc).2
        rw [hgU w hu] at hcol
        exact ((by decide : ¬ ((0 : Fin 6) = 1 ∨ (0 : Fin 6) = 3)) hcol).elim
      · simp [hp]
      · simp [hq]
      · rw [hx] at hc
        exact (hxC hc).elim
      · rw [hy] at hc
        exact (hyC hc).elim
    · intro hw
      rcases Finset.mem_insert.mp hw with hp | hq
      · rw [hp]
        exact Finset.mem_inter.mpr ⟨hpC, hpT⟩
      · have hq' := Finset.mem_singleton.mp hq
        rw [hq']
        exact Finset.mem_inter.mpr ⟨hqC, hqT⟩
  have hRT : R ∩ T = {y} := by
    ext w
    constructor
    · intro hw
      obtain ⟨hr, ht⟩ := Finset.mem_inter.mp hw
      rcases hcases w ht with hu | hp | hq | hx | hy
      · have hcol := (hRQ w hr).2
        rw [hgU w hu] at hcol
        exact ((by decide : ¬ ((0 : Fin 6) = 2 ∨ (0 : Fin 6) = 3)) hcol).elim
      · rw [hp] at hr
        exact (hRout p hr hpC).elim
      · rw [hq] at hr
        exact (hRout q hr hqC).elim
      · rw [hx] at hr
        have hcol := (hRQ x hr).2
        rw [hgX] at hcol
        exact ((by decide : ¬ ((1 : Fin 6) = 2 ∨ (1 : Fin 6) = 3)) hcol).elim
      · exact Finset.mem_singleton.mpr hy
    · intro hw
      rw [Finset.mem_singleton.mp hw]
      exact Finset.mem_inter.mpr ⟨hyR, hyT⟩
  have reachConn (L : Fin G.n → Prop) (s : Fin G.n) (S : Finset (Fin G.n))
      (hS : ∀ w, w ∈ S ↔ Within G.graph L s w) :
      ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b := by
    have liftPath : ∀ w, Within G.graph L s w → Within G.graph (fun z => z ∈ S) s w := by
      intro w path
      induction path with
      | refl hs => exact .refl ((hS s).2 (.refl hs))
      | step path adj hz ih =>
        exact .step ih adj ((hS _).2 (.step path adj hz))
    intro a ha b hb
    exact (liftPath a ((hS a).1 ha)).reverse.trans (liftPath b ((hS b).1 hb))
  have hcontact : ∃ a ∈ C, ∃ b ∈ R, G.graph.Adj a b :=
    UniqueNeighbourContactByTemporarySpareSwitch.unique_neighbour_contact_by_temporary_spare_switch
      G T A B U p q x y g hcrit hconn hsep hT hA hB hnd hTU hUW hU hi
      hg hgU hgV hgy hxy hqC htriple hno
  obtain ⟨hK, k, hk, hkpq, hkyp, hkyx, hkU, hkUW⟩ :=
    UniqueNeighbourOppositePrescription.unique_neighbour_opposite_prescription
      G T A B U p q x y g hcrit hsep hT hA hnd hTU hUW hU hi
      hg hgU hgP hgQ hgX hgy hxy hqC (htriple 4 (by decide)) hcontact
  have hthree : ∃ v ∈ D, g v = 3 := by
    by_contra hn
    have hone : ∀ w, P w → g w = 1 := by
      intro w hw
      rcases hw.2 with h | h
      · exact h
      · exact (hn ⟨w, hw.1, h⟩).elim
    have hsame : ∀ w, Within G.graph P p w → w = p := by
      intro w path
      induction path with
      | refl _ => rfl
      | step path adj hz ih =>
        exact (hg _ path.finish.1 _ hz.1 adj
          ((hone _ path.finish).trans (hone _ hz).symm)).elim
    have hpq : p ≠ q := by
      intro h
      rw [h] at hnd
      simp at hnd
    exact hpq (hsame q hpqLink).symm
  obtain ⟨v, hvD, hv3⟩ := hthree
  have hxv : g x ≠ g v := by
    rw [hgX, hv3]
    decide
  obtain ⟨e, he, hsw, hout⟩ := SwitchOne.switch_one G D g x v hxD hvD hxv hg
  rw [hgX, hv3] at hsw hout
  have hep : e p = 1 := (hout p hpD hxpNo).trans hgP
  have hxqNo : ¬ Within G.graph P x q :=
    fun h => hxpNo (h.trans hpqLink.reverse)
  have heq : e q = 1 := (hout q hqD hxqNo).trans hgQ
  have hex : e x = 3 := by
    calc
      e x = (Equiv.swap (1 : Fin 6) 3) (g x) :=
        hsw x hxD (.refl ⟨hxD, Or.inl hgX⟩)
      _ = 3 := by simp [hgX]
  have hxyNo : ¬ Within G.graph P x y := fun h => hy13 h.finish.2
  have hey : e y = 2 := (hout y hyD hxyNo).trans hgy
  have heOr : ∀ w ∈ D, e w = g w ∨ e w = (Equiv.swap 1 3) (g w) := by
    intro w hw
    by_cases h : Within G.graph P x w
    · exact Or.inr (hsw w hw h)
    · exact Or.inl (hout w hw h)
  exact UniqueNeighbourFinishFromPrescriptions.unique_neighbour_finish_from_prescriptions
    G T A B U C R p q x y g e k hcrit hsep hT hA hnd hTU hUW hU hi
    hCRD hCR hCT hRT (reachConn P p C hC) (reachConn Q y R hR) hcontact hxy
    hg he hgU hgP hgQ hgX hgy hep heq hex hey heOr
    (fun w hw => (hCP w hw).2) (fun w hw => (hRQ w hw).2)
    hK hk hkpq hkyp hkyx hkU hkUW

end PaperFour.UniqueNeighbourIsolateSplitCriticalSix

#print axioms PaperFour.UniqueNeighbourIsolateSplitCriticalSix.unique_neighbour_isolate_split_critical_six
