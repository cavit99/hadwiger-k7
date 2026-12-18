import PaperFour.ReversibleCollapsedRoutesOrPathGate
import PaperFour.ReversibleGateGluing
import PaperFour.WalkNodup

namespace PaperFour.ReversibleTwoResidualForcesOwnedRoutes
open C21 C21.Graph Finset
open scoped Classical
private abbrev ownedRouteConn (G : Graph) (S : Finset (Fin G.n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun z => z ∈ S) a b

private theorem ownedRouteConn_singleton (G : Graph) (u : Fin G.n) :
    ownedRouteConn G {u} := by
  intro a ha b hb
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
  exact Within.refl (by simp)

private theorem ownedRouteConn_insert (G : Graph) (S : Finset (Fin G.n))
    (u v : Fin G.n) (hv : v ∈ S) (e : G.graph.Adj u v)
    (hS : ownedRouteConn G S) : ownedRouteConn G (insert u S) := by
  have reach : ∀ a ∈ insert u S,
      Within G.graph (fun z => z ∈ insert u S) a v := by
    intro a ha
    rcases Finset.mem_insert.mp ha with hau | haS
    · rw [hau]
      exact Within.step (Within.refl (by simp)) e (Finset.mem_insert_of_mem hv)
    · exact Within.mono (fun _ hz => Finset.mem_insert_of_mem hz) (hS a haS v hv)
  intro a ha b hb
  exact (reach a ha).trans (reach b hb).reverse

private theorem ownedWalk_start_mem (G : Graph) {u v : Fin G.n}
    (p : G.graph.Walk u v) : u ∈ p.support := by
  cases p <;> simp [SimpleGraph.Walk.support]

private theorem ownedWalk_finish_mem (G : Graph) {u v : Fin G.n}
    (p : G.graph.Walk u v) : v ∈ p.support := by
  induction p with
  | nil => simp [SimpleGraph.Walk.support]
  | @cons a b c e q ih =>
      change c ∈ a :: q.support
      exact List.mem_cons.mpr (Or.inr ih)

private theorem ownedWalk_support_conn (G : Graph) {u v : Fin G.n}
    (p : G.graph.Walk u v) : ownedRouteConn G p.support.toFinset := by
  induction p with
  | @nil a =>
      simpa [SimpleGraph.Walk.support] using ownedRouteConn_singleton G a
  | @cons a b c e q ih =>
      have hb : b ∈ q.support.toFinset :=
        List.mem_toFinset.mpr (ownedWalk_start_mem G q)
      simpa only [SimpleGraph.Walk.support, List.toFinset_cons] using
        ownedRouteConn_insert G q.support.toFinset a b hb e ih

private theorem ownedWalk_support_singleton (G : Graph) {u v : Fin G.n}
    (p : G.graph.Walk u v) (hn : p.support.Nodup) (huv : u = v) :
    p.support.toFinset = {v} := by
  revert hn huv
  cases p with
  | nil =>
      intro _ _
      simp [SimpleGraph.Walk.support]
  | cons =>
      intro hn huv
      simp only [SimpleGraph.Walk.support] at hn
      exfalso
      apply (List.nodup_cons.mp hn).1
      rw [huv]
      exact ownedWalk_finish_mem G _
private theorem ownedWalk_erase_start_conn (G : Graph) {u v : Fin G.n}
    (p : G.graph.Walk u v) (hn : p.support.Nodup) :
    ownedRouteConn G (p.support.toFinset.erase u) := by
  revert hn
  induction p with
  | nil =>
      intro _ x hx
      exact ((Finset.mem_erase.mp hx).1
        (by simpa [SimpleGraph.Walk.support] using (Finset.mem_erase.mp hx).2)).elim
  | @cons a b c e q ih =>
      intro hn
      change (a :: q.support).Nodup at hn
      have ha : a ∉ q.support.toFinset := by
        intro hm
        exact (List.nodup_cons.mp hn).1 (List.mem_toFinset.mp hm)
      have heq : ((SimpleGraph.Walk.cons e q).support.toFinset).erase a =
          q.support.toFinset := by
        ext z
        by_cases hz : z = a
        · rw [hz]
          constructor
          · intro hm
            exact ((Finset.mem_erase.mp hm).1 rfl).elim
          · intro hm
            exact (ha hm).elim
        · simp only [SimpleGraph.Walk.support, List.toFinset_cons, Finset.mem_erase,
            Finset.mem_insert, hz, false_or]
          exact ⟨And.right, fun hm => ⟨hz, hm⟩⟩
      rw [heq]
      exact ownedWalk_support_conn G q
private theorem ownedWalk_erase_finish_conn (G : Graph) {u v : Fin G.n}
    (p : G.graph.Walk u v) (hn : p.support.Nodup) :
    ownedRouteConn G (p.support.toFinset.erase v) := by
  revert hn
  induction p with
  | nil =>
      intro _ x hx
      exact ((Finset.mem_erase.mp hx).1
        (by simpa [SimpleGraph.Walk.support] using (Finset.mem_erase.mp hx).2)).elim
  | @cons a b c e q ih =>
      intro hn
      change (a :: q.support).Nodup at hn
      obtain ⟨ha, hq⟩ := List.nodup_cons.mp hn
      have hac : a ≠ c := by
        intro he
        apply ha
        rw [he]
        exact ownedWalk_finish_mem G q
      have heq : ((SimpleGraph.Walk.cons e q).support.toFinset).erase c =
          insert a (q.support.toFinset.erase c) := by
        ext z
        simp only [SimpleGraph.Walk.support, List.toFinset_cons, Finset.mem_erase,
          Finset.mem_insert]
        by_cases hz : z = a
        · rw [hz]
          exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hac, Or.inl rfl⟩⟩
        · simp only [hz, false_or]
      rw [heq]
      by_cases hbc : b = c
      · have hs := ownedWalk_support_singleton G q hq hbc
        have hempty : ({c} : Finset (Fin G.n)).erase c = ∅ := by
          ext z
          constructor
          · intro hz
            obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hz
            exact (hne (Finset.mem_singleton.mp hm)).elim
          · intro hz
            simp at hz
        rw [hs, hempty]
        simpa using ownedRouteConn_singleton G a
      · have hb : b ∈ q.support.toFinset.erase c :=
          Finset.mem_erase.mpr ⟨hbc, List.mem_toFinset.mpr (ownedWalk_start_mem G q)⟩
        exact ownedRouteConn_insert G _ a b hb e (ih hq)

theorem reversible_two_residual_forces_owned_routes : ∀ (G : Graph) (T A B U P R X Y : Finset (Fin G.n)) (y t : Fin G.n) (l : G.graph.Walk y t) (f g : Fin G.n → Fin 6), let D := A ∪ T; let L := l.support.toFinset; let conn := fun S : Finset (Fin G.n) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b; let touch := fun S S' : Finset (Fin G.n) => ∃ a ∈ S, ∃ b ∈ S', G.graph.Adj a b; let proper := fun c : Fin G.n → Fin 6 => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → c a ≠ c b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ v, v ∈ T ↔ v ∉ A ∧ v ∉ B) → T = U ∪ P ∪ {y,t} → Disjoint U (P ∪ {y,t}) → Disjoint P {y,t} → y ≠ t → U.card = 3 → P.card = 2 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → touch {y} P → proper f → proper g → (∀ u ∈ U, g u = 0) → (∀ p ∈ P, g p = 1 ∧ f p = 1) → g y = 2 → g t = 3 → f t = 1 → (∀ v ∈ D, f v = g v ∨ f v = Equiv.swap (1 : Fin 6) 3 (g v)) → l.IsPath → R ⊆ D → L ⊆ D \ R → R ∩ T = P → L ∩ T = {y,t} → conn R → (∀ v ∈ R, g v = 1 ∨ g v = 4) → (∀ v ∈ L, g v = 2 ∨ g v = 3) → Disjoint X Y → U ⊆ X ∪ Y → (∀ W ∈ [X,Y], W ⊆ D \ (R ∪ L) ∧ (W ∩ U).Nonempty ∧ conn W ∧ ∀ a ∈ W, ∀ b ∈ D \ (R ∪ L), G.graph.Adj a b → b ∈ W) → touch X {t} → touch Y {y} → ¬ touch X {y} → ¬ touch Y {t} → ∃ F K : Finset (Fin G.n), Disjoint F K ∧ conn F ∧ conn K ∧ ((F ⊆ D \ (R ∪ X ∪ Y) ∧ y ∈ F ∧ t ∈ F ∧ K ⊆ D \ R ∧ (K ∩ X).Nonempty ∧ (K ∩ Y).Nonempty) ∨ (F ⊆ D \ (R ∪ X ∪ Y) ∧ K ⊆ D \ (R ∪ X ∪ Y) ∧ y ∈ F ∧ t ∈ K ∧ touch F X ∧ touch K Y)) := by
  intro G T A B U P R X Y y t l f g
  dsimp only
  intro hcrit hsep hcover hT hUdis hPdis hyt hUcard hPcard hind hYP
    hf hg hUcol hPcol hgy hgt hft hswap hpath hR hL hRT hLT hconnR hRcol
    hLcol hXY hU hcomp hXt hYy hXy hYt
  let D := A ∪ T
  let L := l.support.toFinset
  have hX := hcomp X (by simp)
  have hY := hcomp Y (by simp)
  have shrink (W : Finset (Fin G.n)) (hW : W ⊆ D \ (R ∪ L)) : W ⊆ D \ R := by
    intro v hv
    obtain ⟨hvD, hvRL⟩ := Finset.mem_sdiff.mp (hW hv)
    exact Finset.mem_sdiff.mpr ⟨hvD, fun hvR => hvRL (Finset.mem_union.mpr (Or.inl hvR))⟩
  have hXne : X.Nonempty := by
    obtain ⟨v, hv⟩ := hX.2.1
    exact ⟨v, (Finset.mem_inter.mp hv).1⟩
  have hYne : Y.Nonempty := by
    obtain ⟨v, hv⟩ := hY.2.1
    exact ⟨v, (Finset.mem_inter.mp hv).1⟩
  have hLavoid : L ⊆ D \ (R ∪ X ∪ Y) := by
    intro v hv
    obtain ⟨hvD, hvR⟩ := Finset.mem_sdiff.mp (hL hv)
    refine Finset.mem_sdiff.mpr ⟨hvD, ?_⟩
    intro hm
    rcases Finset.mem_union.mp hm with hrx | hy
    · rcases Finset.mem_union.mp hrx with hr | hx
      · exact hvR hr
      · exact (Finset.mem_sdiff.mp (hX.1 hx)).2 (Finset.mem_union.mpr (Or.inr hv))
    · exact (Finset.mem_sdiff.mp (hY.1 hy)).2 (Finset.mem_union.mpr (Or.inr hv))
  rcases PaperFour.ReversibleCollapsedRoutesOrPathGate.reversible_collapsed_routes_or_path_gate
    G D R X Y y t l hyt hpath hLavoid (shrink X hX.1) (shrink Y hY.1)
    hXY hXne hYne hX.2.2.1 hY.2.2.1 with hgate | hroutes
  · obtain ⟨w, hw, hgate⟩ := hgate
    have hLD : L ⊆ D := by
      intro v hv
      exact (Finset.mem_sdiff.mp (hL hv)).1
    have hn : l.support.Nodup := by
      first
      | exact hpath.support_nodup
      | exact hpath.nodup_support
      | exact hpath
      | simpa only [SimpleGraph.Walk.isPath_def] using hpath
      | exact?
    exact False.elim (PaperFour.ReversibleGateGluing.reversible_gate_gluing
      G T A B U P R L X Y y t w f g hcrit hsep hcover hT hUdis hPdis hyt
      hUcard hPcard hind hYP hf hg hUcol hPcol hgy hgt hft hswap hR hLD hRT hLT
      hconnR (ownedWalk_support_conn G l) (ownedWalk_erase_start_conn G l hn)
      (ownedWalk_erase_finish_conn G l hn) hRcol hLcol hXY hU hcomp
      hXt hYy hXy hYt hw hgate)
  · exact hroutes

end PaperFour.ReversibleTwoResidualForcesOwnedRoutes

#print axioms PaperFour.ReversibleTwoResidualForcesOwnedRoutes.reversible_two_residual_forces_owned_routes
