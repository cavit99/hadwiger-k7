import Section6Pilot.RouteAttachments
import Section6Pilot.CensusBase
import Section6Pilot.JointData
namespace Section6Pilot.JointCase
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open scoped Classical
def labels (x : Nat) : Labels := univ.filter fun i => x.testBit i.val

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}

theorem usable (d split : Nat) (size : (labels d).card = 3)
    (test : ∀ i j : Fin 7, i ∉ labels d → j ∉ labels d → Census.bit 241493 i j = true →
      split.testBit i.val ≠ split.testBit j.val)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 241493 i j = true) :
    Eligible G t (labels d) :=
  ⟨size, fun i => split.testBit i.val, fun i hi j hj h => test i j hi hj ((adj i j).mp h)⟩

theorem chooseBoth
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 241493 i j = true) :
    Nonempty (Selection G t A B (labels 7) × Selection G t B A (labels 100)) := by
  obtain ⟨sel⟩ := both_sides t lit crit sep cut ha hb
  exact ⟨(sel _ (usable 7 8 (by decide) (by decide +kernel) adj)).1,
    (sel _ (usable 100 9 (by decide) (by decide +kernel) adj)).2⟩

set_option maxHeartbeats 12000000
def codes (d : Nat) := if d = 7 then [120,104,88,72,56,40,24,8] else [27,25,19,17,11,9,3,1]

theorem allows (d : Nat) (hd : d = 7 ∨ d = 100)
    (r : Selection G t A B (labels d)) : ∃ i ∈ codes d, r.I = labels i := by
  have possible (w : Labels) (hw : w.Nonempty)
      (ok : ∀ J : Labels, J ⊆ w → w.min' hw ∈ J → ∃ i ∈ codes d, J = labels i)
      (eq : w = univ \ labels d) : ∃ i ∈ codes d, r.I = labels i := by
    subst w
    exact ok _ r.sub (r.least hw)
  rcases hd with rfl|rfl
  · exact possible (univ \ labels 7) (by decide) (by decide +kernel) rfl
  · exact possible (univ \ labels 100) (by decide) (by decide +kernel) rfl

#print axioms chooseBoth
#print axioms allows
end Section6Pilot.JointCase
