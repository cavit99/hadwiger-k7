import SevenColour.TripleLift

/-! At the end of any complete sequence the total density is too low for
a five-clique rooted at W. Thus every terminating sequence incurs a loss. -/

namespace SevenColour.Triple

open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset

theorem Completions.reserve {n : ℕ} {J H : SimpleGraph (Fin n)} {S F Z : Finset (Fin n)}
    (steps : Completions Z J S H F) :
    ∀ x ∈ S ∪ Fᶜ, ∀ y ∈ S ∪ Fᶜ, J.Adj x y → H.Adj x y := by
  induction steps with
  | stop => exact fun _ _ _ _ e => e
  | @more J S A L F p tail ih =>
    have safe (x) (h : x ∈ S ∪ Fᶜ) : x ∉ A := by
      intro a
      rcases mem_union.mp h with s | f
      · exact mem_compl.mp (mem_sdiff.mp (p.allowed a)).1 s
      exact mem_compl.mp f (tail.survive.1 (mem_union_right _ a))
    have sub : S ∪ Fᶜ ⊆ S ∪ A ∪ Fᶜ := union_subset (subset_union_left.trans subset_union_left) subset_union_right
    exact fun x a y b e => ih x (sub a) y (sub b) ⟨safe x a,safe y b,Or.inl e⟩

variable {G : Graph} {x y z : Fin G.n} {W F : Finset (Fin G.n)} {J : SimpleGraph (Fin G.n)}

theorem Witness.persists (h : Witness G x y z W)
    (steps : Completions W G.graph {x,y,z} J F) :
    Witness ⟨G.n,J⟩ x y z W := by
  have keep := steps.reserve
  have m : x ∈ ({x,y,z} : Finset (Fin G.n)) ∪ Fᶜ := by simp
  have n : y ∈ ({x,y,z} : Finset (Fin G.n)) ∪ Fᶜ := by simp
  have o : z ∈ ({x,y,z} : Finset (Fin G.n)) ∪ Fᶜ := by simp
  refine ⟨keep x m y n h.xy,keep x m z o h.xz,h.yz,h.order,h.away,?_⟩
  intro a ha
  have k := keep a (mem_union_right _ (steps.roots h.away ha))
  obtain ⟨p,q⟩ := h.sees a ha
  exact ⟨k y n p,q.imp (k x m) (k z o)⟩

theorem terminal_deficit (dvorak : RootedTargets) (facts : SevenCutFacts G)
    (free : ¬ IsMinor K7 G.graph) (h : Witness G x y z W)
    (steps : Completions W G.graph {x,y,z} J F)
    (done : ∀ A, ¬ Piece ⟨G.n,J⟩ F W A) :
    (restrictTo ⟨G.n,J⟩ Fᶜ).edges + 10 < 4 * Fᶜ.card := by
  apply lt_of_not_ge
  intro total
  have noMinor := free_after facts free h.three h.order h.away steps
  obtain ⟨r,eq⟩ := label_set ⟨G.n,J⟩ W h.order
  have wd := steps.roots h.away
  rcases clique_or_piece_total (G := ⟨G.n,J⟩) dvorak total h.order wd r eq with hm | ex
  · obtain ⟨M⟩ := hm
    exact noMinor ((h.persists steps).close steps.survive.1 wd r eq M)
  obtain ⟨A,p⟩ := ex
  exact done A p.toPiece

/-- Edges minus four times the number of active vertices. -/
noncomputable def potential {n : ℕ} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℤ :=
  ((restrictTo ⟨n,H⟩ Sᶜ).edges : ℤ) - 4 * (Sᶜ.card : ℤ)

theorem step_of_drop {n : ℕ} {H L : SimpleGraph (Fin n)} {S U Z : Finset (Fin n)}
    (steps : Completions Z H S L U) (lt : potential L U < potential H S) :
    ∃ J F A, Completions Z H S J F ∧ MaximalPiece ⟨n,J⟩ F Z A ∧
      potential (completeAt ⟨n,J⟩ F A).graph (F ∪ A) < potential J F := by
  induction steps with
  | stop => exact (lt_irrefl _ lt).elim
  | @more J F A L U p rest ih =>
    by_cases h : potential (completeAt ⟨n,J⟩ F A).graph (F ∪ A) < potential J F
    · exact ⟨J,F,A,.stop _ _,p,h⟩
    obtain ⟨K,V,B,prev,m,b⟩ := ih (lt_of_lt_of_le lt (le_of_not_gt h))
    exact ⟨K,V,B,.more p prev,m,b⟩

/-- A violation of (4) forces an actual density-losing completion, and
the corresponding original four-boundary piece. The four upstream
hypotheses are the same as for §2. -/
theorem forced_drop (maderConn : MaderConnectivity) (maderEdges : MaderEdgeBound)
    (rst : RSTDegrees) (dvorak : RootedTargets) (G : Graph)
    (free : ¬ IsMinor K7 G.graph) (critical : CriticalAt 7 G)
    (x y z : Fin G.n) (W : Finset (Fin G.n)) (h : Witness G x y z W) :
    ∃ J F A, Completions W G.graph {x,y,z} J F ∧
      MaximalPiece ⟨G.n,J⟩ F W A ∧ FourOutside ⟨G.n,J⟩ F ∧
      ¬ IsMinor K7 J ∧ SevenSide G A ∧ {x,y,z} ⊆ G.boundary A ∧
      (G.boundary A \ {x,y,z}).card = 4 ∧
      (Graph.mk G.n J).boundary A \ F = G.boundary A \ {x,y,z} ∧
      (∀ u ∈ A, ∀ v, J.Adj u v ↔ G.graph.Adj u v) ∧
      potential (completeAt ⟨G.n,J⟩ F A).graph (F ∪ A) < potential J F := by
  have facts := section_two maderConn maderEdges rst dvorak G free critical
  obtain ⟨L,U,steps,done⟩ := terminate W G.graph {x,y,z}
  have endBound := terminal_deficit dvorak facts free h steps done
  have startBound := deletion_density facts.initial _ h.three.le
  have lt : potential L U < potential G.graph {x,y,z} := by
    unfold potential
    change ((restrictTo ⟨G.n,L⟩ Uᶜ).edges : ℤ) - _ <
      ((restrictTo G ({x,y,z} : Finset (Fin G.n))ᶜ).edges : ℤ) - _
    omega
  obtain ⟨J,F,A,past,p,loss⟩ := step_of_drop steps lt
  obtain ⟨original,eq,same⟩ := past.original p.toPiece
  obtain ⟨s,sub,four⟩ := original.seven facts.conn h.three h.order h.away
  exact ⟨J,F,A,past,p,past.four (initial_four facts.conn h.three),
    free_after facts free h.three h.order h.away past,s,sub,four,eq,same,loss⟩

#check forced_drop
#print axioms forced_drop

end SevenColour.Triple
