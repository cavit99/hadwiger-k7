import Section6Pilot.JointContact
namespace Section6Pilot.JointCase
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
set_option maxHeartbeats 3000000
theorem exclude241493 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G) (hc : PaperFour.Cut G T)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 241493 i j = true) : False := by
  obtain ⟨r,s⟩ := chooseBoth lit crit sep cut ha hb adj
  obtain ⟨i,mi,hi⟩ := allows 7 (.inl rfl) r
  obtain ⟨j,mj,hj⟩ := allows 100 (.inr rfl) s
  simp [codes] at mi mj
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases mj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_433_130
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_433_132
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_433_134
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_433_136
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_433_138
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_433_140
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_433_142
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_433_144
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_435_130
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_435_132
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_435_134
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_435_136
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_435_138
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_435_140
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_435_142
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_435_144
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_437_130
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_437_132
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_437_134
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_437_136
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_437_138
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_437_140
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_437_142
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_437_144
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_439_130
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_439_132
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_439_134
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_439_136
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_439_138
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_439_140
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_439_142
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_439_144
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_441_130
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_441_132
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_441_134
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_441_136
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_441_138
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_441_140
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_441_142
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_441_144
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_443_130
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_443_132
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_443_134
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_443_136
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_443_138
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_443_140
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_443_142
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_443_144
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_445_130
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_445_132
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_445_134
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_445_136
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_445_138
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_445_140
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_445_142
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_445_144
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_447_130
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_447_132
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_447_134
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_447_136
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_447_138
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_447_140
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_447_142
  · exact incompatible crit hc sep cut adj r s hi hj cert241493_447_144
#print axioms exclude241493
end Section6Pilot.JointCase
