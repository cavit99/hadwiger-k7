import PaperFour.ChooseIncidences
import PaperFour.FixedContract

namespace PaperFour.IntersectingTwoHubProfiles
open C21 C21.Graph Finset
open scoped Classical
private theorem inducedReachable (G : Graph) (S : Finset (Fin G.n))
    {a b : Fin G.n} (p : Within G.graph (fun x => x ∈ S) a b) :
    ∀ (ha : a ∈ S) (hb : b ∈ S),
      (G.graph.induce (↑S : Set (Fin G.n))).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | refl h =>
      intro ha hb
      exact ⟨.nil⟩
  | step q adj hz ih =>
      intro ha hb
      obtain ⟨w⟩ := ih ha q.finish
      have e : (G.graph.induce (↑S : Set (Fin G.n))).Adj
          ⟨_, q.finish⟩ ⟨_, hb⟩ := by
        exact adj
      exact ⟨w.append (.cons e .nil)⟩
private theorem colourFromTwoHubs (G : Graph)
    (critical : Paper2.MinorMinimalNonSixColourable G.graph)
    (Y S R U P : Finset (Fin G.n))
    (hSR : Disjoint S R) (hUS : U ⊆ S) (hPR : P ⊆ R)
    (hYS : ∀ x ∈ Y, x ∈ S → x ∈ U)
    (hYR : ∀ x ∈ Y, x ∈ R → x ∈ P)
    (hiU : G.graph.IsIndepSet (↑U : Set (Fin G.n)))
    (hiP : G.graph.IsIndepSet (↑P : Set (Fin G.n)))
    (hS : ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun x => x ∈ S) a b)
    (hR : ∀ a ∈ R, ∀ b ∈ R, Within G.graph (fun x => x ∈ R) a b)
    (hnS : ∃ a ∈ S, ∃ b ∈ S, a ≠ b)
    (ht : ∃ a ∈ S, ∃ b ∈ R, G.graph.Adj a b) :
    ∃ g : Fin G.n → Fin 6,
      (∀ x ∈ Y, ∀ y ∈ Y, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ U, ∀ y ∈ U, g x = g y) ∧
      (∀ x ∈ P, ∀ y ∈ P, g x = g y) ∧
      ∀ x ∈ U, ∀ y ∈ P, g x ≠ g y := by
  let C : Set (Fin G.n) := ↑S
  let X : Set (Fin G.n) := C ∪ (↑R : Set (Fin G.n))
  have hCX : C ⊆ X := fun _ hx => Or.inl hx
  have toRest (x : Fin G.n) (hx : x ∈ R) : x ∈ X \ C :=
    ⟨Or.inr hx, fun hs => Finset.disjoint_left.mp hSR hs hx⟩
  have fromRest (x : Fin G.n) (hx : x ∈ X \ C) : x ∈ R := by
    have hx' : x ∈ C ∨ x ∈ R := hx.1
    exact hx'.resolve_left hx.2
  obtain ⟨a, ha, b, hb, hab⟩ := hnS
  have hpre : (G.graph.induce C).Preconnected := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩
    exact inducedReachable G S (hS v hv w hw) hv hw
  letI : Nonempty C := ⟨⟨a, ha⟩⟩
  have hconn : (G.graph.induce C).Connected := by
    first
    | exact { preconnected := hpre, nonempty := inferInstance }
    | exact ⟨hpre⟩
    | exact ⟨hpre, inferInstance⟩
    | exact ⟨inferInstance, hpre⟩
    | exact hpre.connected
    | constructor <;> first | exact hpre | infer_instance
  have hiC : G.graph.IsIndepSet ((↑Y : Set (Fin G.n)) ∩ C) := by
    intro v hv w hw hvw
    exact hiU (hYS v hv.1 hv.2) (hYS w hw.1 hw.2) hvw
  have hiRest : G.graph.IsIndepSet ((↑Y : Set (Fin G.n)) ∩ (X \ C)) := by
    intro v hv w hw hvw
    exact hiP (hYR v hv.1 (fromRest v hv.2)) (hYR w hw.1 (fromRest w hw.2)) hvw
  obtain ⟨g, hgC, hgR, hgCross, hgY⟩ :=
    Paper2.ExtMader.sixColourable_after_component_contractions critical hCX hconn
      (show a ∈ C from ha) (show b ∈ C from hb) hab hiC hiRest
  have eqR {v w : Fin G.n} (p : Within G.graph (fun x => x ∈ R) v w) :
      g v = g w := by
    induction p with
    | refl _ => rfl
    | step q adj hz ih =>
        exact ih.trans (hgR _ (toRest _ q.finish) _ (toRest _ hz) adj)
  refine ⟨g, hgY, ?_, ?_, ?_⟩
  · intro v hv w hw
    exact hgC v (hUS hv) w (hUS hw)
  · intro v hv w hw
    exact eqR (hR v (hPR hv) w (hPR hw))
  · obtain ⟨k, hk, j, hj, hkj⟩ := ht
    intro v hv w hw he
    exact hgCross k hk j (toRest j hj) hkj
      ((hgC v (hUS hv) k hk).symm.trans (he.trans (eqR (hR w (hPR hw) j hj))))
theorem intersecting_two_hub_profiles : ∀ (G : Graph) (A B T D H L : Finset (Fin G.n)) (M : Fin G.n → Finset (Fin G.n)), let conn := fun (X : Finset (Fin G.n)) => ∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun x => x ∈ X) a b; let touch := fun (X Y : Finset (Fin G.n)) => ∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → D ⊆ T → H.Nonempty → L.Nonempty → H ⊆ B → L ⊆ B → Disjoint H L → conn H → conn L → touch H L → (∀ x ∈ T, x ∈ M x ∧ M x ⊆ insert x B ∧ conn (M x) ∧ Disjoint (M x) H ∧ Disjoint (M x) L ∧ (touch (M x) H ∨ touch (M x) L)) → (∀ x ∈ D, touch (M x) H ∧ touch (M x) L) → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (M x) (M y)) → ∃ tag : Fin G.n → Bool, ∀ (U P : Finset (Fin G.n)), U ⊆ T → P ⊆ T → U.card = 3 → P.card = 2 → Disjoint U P → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑P : Set (Fin G.n)) → (∃ e : Bool, (∀ x ∈ U \ D, tag x = e) ∧ (∀ x ∈ P \ D, tag x = !e)) → ∃ g : Fin G.n → Fin 6, (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → g x ≠ g y) ∧ (∀ x ∈ U, ∀ y ∈ U, g x = g y) ∧ (∀ x ∈ P, ∀ y ∈ P, g x = g y) ∧ ∀ x ∈ U, ∀ y ∈ P, g x ≠ g y := by
  classical
  intro G A B T D H L M
  dsimp only
  intro hcrit hsep hT _ hH hL hHB hLB hHL hcH hcL htouch hM hboth hbags
  have hmin : Paper2.MinorMinimalNonSixColourable G.graph := by
    first
    | exact hcrit
    | exact (G.critical_iff_paper2).mp hcrit
    | apply (G.critical_iff_paper2).mp
      first
      | simpa only [SevenColour.CriticalAt, C21.Graph.Critical] using hcrit
      | exact?
    | exact?
  obtain ⟨hAB, _⟩ := hsep
  have outsideB (x : Fin G.n) (hx : x ∈ A ∪ T) : x ∉ B := by
    rcases Finset.mem_union.mp hx with ha | ht
    · exact Finset.disjoint_left.mp hAB ha
    · exact ((hT x).mp ht).2
  let conn (S : Finset (Fin G.n)) :=
    ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun x => x ∈ S) a b
  let touch (S R : Finset (Fin G.n)) :=
    ∃ a ∈ S, ∃ b ∈ R, G.graph.Adj a b
  let grow (K W : Finset (Fin G.n)) :=
    K ∪ Finset.univ.filter (fun x => ∃ w ∈ W, x ∈ M w)
  have memGrow (K W : Finset (Fin G.n)) (x : Fin G.n) :
      x ∈ grow K W ↔ x ∈ K ∨ ∃ w ∈ W, x ∈ M w := by
    simp [grow]
  have rootGrow (K W : Finset (Fin G.n)) (hW : W ⊆ T) :
      W ⊆ grow K W := by
    intro x hx
    exact (memGrow K W x).mpr (Or.inr ⟨x, hx, (hM x (hW hx)).1⟩)
  have projectGrow (K W : Finset (Fin G.n)) (hK : K ⊆ B) (hW : W ⊆ T) :
      ∀ x ∈ A ∪ T, x ∈ grow K W → x ∈ W := by
    intro x hx hxg
    rcases (memGrow K W x).mp hxg with hk | ⟨w, hw, hxm⟩
    · exact (outsideB x hx (hK hk)).elim
    · rcases Finset.mem_insert.mp ((hM w (hW hw)).2.1 hxm) with he | hb
      · exact he.symm ▸ hw
      · exact (outsideB x hx hb).elim
  have connGrow (K W : Finset (Fin G.n)) (hK : K.Nonempty) (hc : conn K)
      (hW : W ⊆ T) (hwc : ∀ w ∈ W, touch (M w) K) : conn (grow K W) := by
    obtain ⟨k, hk⟩ := hK
    have liftK : ∀ x, x ∈ K → x ∈ grow K W :=
      fun x hx => (memGrow K W x).mpr (Or.inl hx)
    have toK : ∀ x ∈ grow K W, Within G.graph (fun v => v ∈ grow K W) x k := by
      intro x hx
      rcases (memGrow K W x).mp hx with hxk | ⟨w, hw, hxm⟩
      · exact Within.mono liftK (hc x hxk k hk)
      · obtain ⟨a, ha, b, hb, hab⟩ := hwc w hw
        have p : Within G.graph (fun v => v ∈ grow K W) x a :=
          Within.mono (fun v hv => (memGrow K W v).mpr (Or.inr ⟨w, hw, hv⟩))
            ((hM w (hW hw)).2.2.1 x hxm a ha)
        exact (p.step hab (liftK b hb)).trans (Within.mono liftK (hc b hb k hk))
    intro x hx y hy
    exact (toK x hx).trans (toK y hy).reverse
  have request (K J U P : Finset (Fin G.n))
      (hK : K.Nonempty) (hJ : J.Nonempty) (hKB : K ⊆ B) (hJB : J ⊆ B)
      (hKJ : Disjoint K J) (hcK : conn K) (hcJ : conn J) (htKJ : touch K J)
      (hMK : ∀ w ∈ T, Disjoint (M w) K) (hMJ : ∀ w ∈ T, Disjoint (M w) J)
      (hU : U ⊆ T) (hP : P ⊆ T) (hnU : U.Nonempty) (hUP : Disjoint U P)
      (hiU : G.graph.IsIndepSet (↑U : Set (Fin G.n)))
      (hiP : G.graph.IsIndepSet (↑P : Set (Fin G.n)))
      (htU : ∀ w ∈ U, touch (M w) K) (htP : ∀ w ∈ P, touch (M w) J) :
      ∃ g : Fin G.n → Fin 6,
        (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → g x ≠ g y) ∧
        (∀ x ∈ U, ∀ y ∈ U, g x = g y) ∧
        (∀ x ∈ P, ∀ y ∈ P, g x = g y) ∧
        ∀ x ∈ U, ∀ y ∈ P, g x ≠ g y := by
    let S := grow K U
    let R := grow J P
    have hSR : Disjoint S R := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases (memGrow K U x).mp hx with hk | ⟨u, hu, hxu⟩
      · rcases (memGrow J P x).mp hy with hj | ⟨v, hv, hxv⟩
        · exact Finset.disjoint_left.mp hKJ hk hj
        · exact Finset.disjoint_left.mp (hMK v (hP hv)) hxv hk
      · rcases (memGrow J P x).mp hy with hj | ⟨v, hv, hxv⟩
        · exact Finset.disjoint_left.mp (hMJ u (hU hu)) hxu hj
        · have huv : u ≠ v := by
            intro he
            exact Finset.disjoint_left.mp hUP hu (he.symm ▸ hv)
          exact Finset.disjoint_left.mp (hbags u (hU hu) v (hP hv) huv) hxu hxv
    have hUS : U ⊆ S := rootGrow K U hU
    have hPR : P ⊆ R := rootGrow J P hP
    obtain ⟨k, hk, j, hj, hkj⟩ := htKJ
    obtain ⟨u, hu⟩ := hnU
    have hkS : k ∈ S := (memGrow K U k).mpr (Or.inl hk)
    have hjR : j ∈ R := (memGrow J P j).mpr (Or.inl hj)
    have huk : u ≠ k := by
      intro he
      exact ((hT u).mp (hU hu)).2 (he.symm ▸ hKB hk)
    exact colourFromTwoHubs G hmin (A ∪ T) S R U P hSR hUS hPR
      (projectGrow K U hKB hU) (projectGrow J P hJB hP) hiU hiP
      (connGrow K U hK hcK hU htU) (connGrow J P hJ hcJ hP htP)
      ⟨u, hUS hu, k, hkS, huk⟩ ⟨k, hkS, j, hjR, hkj⟩
  let tag (x : Fin G.n) : Bool := if touch (M x) H then true else false
  have chooseH (x : Fin G.n) (h : x ∉ D → tag x = true) : touch (M x) H := by
    by_cases hx : x ∈ D
    · exact (hboth x hx).1
    · by_contra hn
      have he := h hx
      simp [tag, hn] at he
  have chooseL (x : Fin G.n) (hx : x ∈ T) (h : x ∉ D → tag x = false) :
      touch (M x) L := by
    by_cases hd : x ∈ D
    · exact (hboth x hd).2
    · have hn : ¬ touch (M x) H := by
        intro ht
        have he := h hd
        simp [tag, ht] at he
      exact ((hM x hx).2.2.2.2.2).resolve_left hn
  have hMH : ∀ x ∈ T, Disjoint (M x) H := fun x hx => (hM x hx).2.2.2.1
  have hML : ∀ x ∈ T, Disjoint (M x) L := fun x hx => (hM x hx).2.2.2.2.1
  have hLH : touch L H := by
    obtain ⟨a, ha, b, hb, hab⟩ := htouch
    exact ⟨b, hb, a, ha, hab.symm⟩
  refine ⟨tag, ?_⟩
  intro U P hU hP hcU _ hUP hiU hiP he
  have hnU : U.Nonempty := Finset.card_pos.mp (by rw [hcU]; decide)
  obtain ⟨e, heU, heP⟩ := he
  cases e with
  | false =>
      exact request L H U P hL hH hLB hHB hHL.symm hcL hcH hLH hML hMH
        hU hP hnU hUP hiU hiP
        (fun x hx => chooseL x (hU hx) fun hd => heU x (Finset.mem_sdiff.mpr ⟨hx, hd⟩))
        (fun x hx => chooseH x fun hd => heP x (Finset.mem_sdiff.mpr ⟨hx, hd⟩))
  | true =>
      exact request H L U P hH hL hHB hLB hHL hcH hcL htouch hMH hML
        hU hP hnU hUP hiU hiP
        (fun x hx => chooseH x fun hd => heU x (Finset.mem_sdiff.mpr ⟨hx, hd⟩))
        (fun x hx => chooseL x (hP hx) fun hd => heP x (Finset.mem_sdiff.mpr ⟨hx, hd⟩))

end PaperFour.IntersectingTwoHubProfiles

#print axioms PaperFour.IntersectingTwoHubProfiles.intersecting_two_hub_profiles
