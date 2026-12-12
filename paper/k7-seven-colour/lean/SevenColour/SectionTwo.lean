import SevenColour.CutSquare

/-! Entry point for the seven-cut conclusions used in §§3, 5 and 6.
The inputs here are the special cases used from the cited theorems. -/

namespace SevenColour

open C21 C21.Graph C21.Graph.RootedSeparation EndCount

/-- Mader's connectivity conclusion for a minimal failure of seven colours. -/
def MaderConnectivity : Prop :=
  ∀ G : Graph, ¬IsMinor K7 G.graph → CriticalAt 7 G → KConnected 7 G

/-- Mader's edge bound in the range needed for clique-minor exclusion. -/
def MaderEdgeBound : Prop :=
  ∀ G : Graph, 7 ≤ G.n → ¬IsMinor K7 G.graph → G.edges + 15 ≤ 5 * G.n

/-- Degree consequences of Rolek–Song–Thomas, Theorem 1.2. -/
def RSTDegrees : Prop :=
  ∀ G : Graph, ¬IsMinor K7 G.graph → CriticalAt 7 G →
    (∀ x, 8 ≤ G.deg x) ∧ ∀ x y, G.deg x = 8 → G.deg y = 8 → x = y

/-- Facts about a fixed minimal failure used in the subsequent arguments. -/
structure SevenCutFacts (G : Graph) : Prop where
  conn : KConnected 7 G
  initial : InitialBounds G
  order : 29 ≤ G.n
  localBounds : LocalBounds G
  avoids : ∀ E A, IsEnd G E → SevenSide G A → Disjoint E (G.boundary A)
  contacts : ∀ A, SevenSide G A → ∀ r : Fin 5 ↪ Fin G.n, rootSet r ⊆ G.boundary A →
    ∀ T : SimpleGraph (Fin 5), edgeCount T ≤ 8 → Nonempty (RootedModel T G r A id)
  noSquare : ∀ A, SevenSide G A → ∀ P ⊆ G.boundary A, ∀ Q ⊆ G.boundary A,
    P.card = 2 → Q.card = 2 → Disjoint P Q →
    (∀ x ∈ P, ∀ y ∈ Q, G.graph.Adj x y) → False

theorem section_two (maderConn : MaderConnectivity) (maderEdges : MaderEdgeBound)
    (rst : RSTDegrees) (dvorak : RootedTargets) (G : Graph)
    (free : ¬ IsMinor K7 G.graph) (critical : CriticalAt 7 G) : SevenCutFacts G := by
  have conn := maderConn G free critical
  obtain ⟨eight,unique⟩ := rst G free critical
  have high : ∃ w, ∀ x, x ≠ w → 9 ≤ G.deg x := by
    by_cases ex : ∃ w, G.deg w = 8
    · obtain ⟨w,e⟩ := ex
      refine ⟨w,?_⟩
      intro x ne
      have n : G.deg x ≠ 8 := fun eq => ne (unique x w eq e)
      have := eight x
      omega
    have n := conn.1
    refine ⟨⟨0,by omega⟩,?_⟩
    intro x _
    have neq : G.deg x ≠ 8 := fun eq => ex ⟨x,eq⟩
    have := eight x
    omega
  have b : InitialBounds G := ⟨maderEdges G conn.1.le free,eight,high⟩
  have facts : LocalBounds G :=
    ⟨eight,high,edge_codegree (dense_of_targets dvorak) b free conn⟩
  exact {
    conn := conn
    initial := b
    order := order_lower b
    localBounds := facts
    avoids := fun _ _ => end_avoids conn facts
    contacts := fun _ side => eight_contacts_on_seven_cut dvorak conn b free side
    noSquare := fun _ side _ ps _ qs => no_square_on_seven_cut dvorak conn b free side ps qs }

#check section_two
#print axioms section_two

end SevenColour
