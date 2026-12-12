import SevenColour.EightForced

namespace SevenColour
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset Eight

variable {G : Graph} {D A B : Finset (Fin G.n)}

private theorem alternative (L : Layout G D) (dv : RootedTargets) (facts : SevenCutFacts G)
    (free : ¬IsMinor K7 G.graph) (crit : CriticalAt 7 G)
    (sa : Shore G D A) (s : G.Separated A B) (ne : B.Nonempty) :
    Expands G A ∨ ∃ i j, i ≠ j ∧ Offers L A i ∧ Offers L A j := by
  rcases dichotomy facts.conn s ne with h | ⟨E,m⟩
  · exact Or.inl h
  rcases Eight.choices L facts sa m with h | ⟨i,bd,_⟩
  · exact Or.inr h
  exact (no_block L dv facts free crit sa.eight m.toSevenSide (sa.apart.mono_left m.sub) i bd).elim

/-- Section 5. The two disjoint opposite edges and the low edge are
encoded in the eight-slot layout. The second side is the whole complement
of the cut and the first side. Neither side needs to be connected. -/
theorem section_five (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedTargets) (free : ¬IsMinor K7 G.graph)
    (crit : CriticalAt 7 G) (facts : CountFacts G) (L : Layout G D)
    (sb : Shore G D B) (b : 2 ≤ B.card) (a : 2 ≤ (B ∪ D)ᶜ.card) : False := by
  let W := (B ∪ D)ᶜ
  obtain ⟨sa,dis,s⟩ := complement_shore sb
  have la := Eight.side_size mc me rst dv free crit a ((card_le_card sa.boundary).trans sa.eight.le)
  have lb := Eight.side_size mc me rst dv free crit b ((card_le_card sb.boundary).trans sb.eight.le)
  have total : W.card + B.card + 8 = G.n := by
    have t := card_add_card_compl (B ∪ D)
    rw [card_union_of_disjoint sb.apart,sb.eight,Fintype.card_fin] at t
    unfold W
    omega
  have rev : G.Separated B W := ⟨dis.symm,fun _ x _ y e => s.2 _ y _ x e.symm⟩
  have left := alternative L dv facts.toSevenCutFacts free crit sa s (card_pos.mp (by omega))
  have right := alternative L dv facts.toSevenCutFacts free crit sb rev
    (card_pos.mp (show 0 < (B ∪ D)ᶜ.card by omega))
  apply free
  rcases left with ea | two
  · rcases right with eb | ⟨i,j,ne,bi,bj⟩
    · exact expanding L dv facts sa sb dis ea eb la lb total
    exact mixed L dv facts.initial sa sb dis ea la bi bj ne
  rcases right with eb | ⟨i,j,_,bi,_⟩
  · obtain ⟨i,j,ne,ai,aj⟩ := two
    exact mixed L dv facts.initial sb sa dis.symm eb lb ai aj ne
  exact two_one L sa sb dis two bi

#print axioms section_five
end SevenColour
