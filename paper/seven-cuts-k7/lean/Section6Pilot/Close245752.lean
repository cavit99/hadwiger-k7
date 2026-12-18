import Section6Pilot.Assemble245752
import Section6Pilot.RevIndexMask
import PaperFour.PaletteCriticalSixBound
namespace Section6Pilot.Assemble245752
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask245752 Attach245752
open RevIndex.Mask245752
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 245752 i j = true) : False := by
  have agree : Realizes G t 245752 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 245752 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  let fallback := fun _ : Nat => False
  obtain ⟨l,r⟩ := bothFacts agree crit conn sep cut h.ha h.hb alpha
    Attach245752.lookup fallback (by rfl) (by rfl)
  apply R245752.unsat (val t A B (rest t A B fallback))
  apply inputs lit h ha hb
  exact ⟨fun a b => b (l.hand3 a), fun a b => b (l.hand9 a),
    fun a b c => (l.split6 a).elim b c, fun a b c => (l.split3 a).elim b c,
    fun a b => b (r.hand3 a), fun a b => b (r.hand23 a), fun a b => b (r.hand16 a),
    fun a b => b (r.hand9 a), fun a b c => (r.split6 a).elim b c,
    fun a b c => (r.split5 a).elim b c, fun a b c => (r.split3 a).elim b c,
    fun a b => b (l.forced23 a), fun a b => b (l.forced16 a), fun a b => b (l.forced9 a),
    fun a b => b (r.forced23 a), fun a b => b (r.forced16 a), fun a b => b (r.forced9 a)⟩
#print axioms exclude
end Section6Pilot.Assemble245752
