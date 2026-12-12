import SevenColour

/-! Review both the hypotheses and the kernel axioms of the active proof. -/
open SevenColour
#print K7
#print C21.Within
#print C21.IsMinor
#print C21.Model
#print C21.Graph.ProperMinor
#print CriticalAt
#print C21.Graph.KConnected
#print Five
#print MaderConnectivity
#print MaderEdgeBound
#print RSTDegrees
#print C21.Graph.RootedSeparation.RootedTargets
#print C21.Graph.RootedSeparation.Allowed
#print C21.Graph.RootedSeparation.Light
#print C21.Graph.RootedSeparation.Side
#print C21.Graph.RootedSeparation.density
#print C21.Graph.RootedSeparation.RootedModel
#print Kempe.pendant
#print Kempe.FiveTargets
#print Kempe.AddLeaf
#print Kempe.StarProperty
#print axioms Kempe.six_roots
#print axioms Kempe.Certified.apply
#print axioms Kempe.terminal_checked
#print axioms Census.checked0
#print axioms Census.checked1
#print axioms Census.checked2
#print axioms Census.checked3
#print axioms Census.checked4
#print axioms Census.checked5
#print axioms Census.checked6
#print axioms Census.checked7
#print axioms Census.checked8
#print axioms Census.coverage
#print axioms section_two
#print axioms section_three
#check finite_lemma
#print axioms finite_lemma
#print SquareBounds
#print axioms square_bounds
#print ThreeCliques
#print axioms lower_bound
#print axioms matching_budget
#print CountFacts
#check section_four
#print axioms section_four
#print axioms Eight.side_size
#print axioms Eight.options
#print axioms Eight.supply_dense
#print axioms Eight.four_signs
#print Eight.Layout
#print Eight.Shore
#print axioms Eight.plans_valid
#print axioms Eight.mixed
#print axioms Eight.expanding
#print axioms Eight.no_block
#check section_five
#print axioms section_five
#print OpponentBound
#print axioms Opponents.Fan.connected
#print axioms Opponents.Fan.piece
#print axioms Opponents.Situation.replace
#print axioms Opponents.Situation.total
#check section_six
#print axioms section_six
#print axioms assign
#print axioms Packing.permutation
#print axioms Packing.Optimal.odd
#print axioms Packing.Optimal.chordless
#print axioms Packing.Cycle.samples
#print axioms Packing.Optimal.capacity
#print axioms Packing.fixed_count
#print axioms Packing.budget_step
#print axioms cycle_budget
#check packing_bound
#print axioms packing_bound
#print SevenConclusion
#check seven_of_inputs
#print axioms seven_of_inputs
#check seven_colourable
#print axioms seven_colourable

example (mc : MaderConnectivity) (me : MaderEdgeBound) (rst : RSTDegrees)
    (dv : C21.Graph.RootedSeparation.RootedTargets)
    (kt : ThreeCliques) (five : Kempe.FiveTargets) (leaf : Kempe.AddLeaf)
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (free : ¬C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G) : G.Colorable 7 :=
  seven_colourable mc me rst dv kt five leaf G free

/-- Guard the public-facing signature independently of SevenConclusion. -/
example (mc : MaderConnectivity) (me : MaderEdgeBound) (rst : RSTDegrees)
    (dv : C21.Graph.RootedSeparation.RootedTargets)
    (kt : ThreeCliques) (five : Kempe.FiveTargets) (leaf : Kempe.AddLeaf)
    (n : ℕ) (G : SimpleGraph (Fin n)) (free : ¬C21.IsMinor K7 G) :
    G.Colorable 7 :=
  seven_of_inputs mc me rst dv kt five leaf ⟨n,G⟩ free
