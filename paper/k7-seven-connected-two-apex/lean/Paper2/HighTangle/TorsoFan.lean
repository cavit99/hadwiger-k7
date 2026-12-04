module

public import Paper2.HighTangle.TorsoNeighbourhood
public import Paper2.HighTangle.AnchoredFan
public import Paper2.HighTangle.Curvature
public import Paper2.HighTangle.DispersedApex

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V I : Type} {G : SimpleGraph V} {marks : Set V}

/-- Once the plane torso has its facial cycles and the exceptional face
cover, the Euler comparison gives a centre with exactly two exceptional
neighbours and a four-fan that lifts through the anchored model. -/
theorem AnchoredTorso.exists_two_labelled_fan [Fintype I] {L : Type} (T : AnchoredTorso G marks)
    [DecidableEq T.Vertex]
    (face : I → Finset T.Vertex) (E K : Finset T.Vertex) (P : Finset I)
    (labels : T.Vertex → Set L)
    (hface : ∀ f, 3 ≤ (face f).card)
    (hbound : ∀ v ∉ E, 7 ≤ degree T.graph v + (labels v).ncard ∧ (labels v).ncard ≤ 3)
    (hcover : ∀ v ∉ E, (∀ f ∈ P, v ∉ face f) → degree T.graph v < 6 → (labels v).ncard ≤ 2)
    (hnbr : ∀ v ∉ E, G.neighborSet (T.anchor v) ⊆ range T.anchor)
    (hgrid : ∀ v ∈ K \ E, labels v = ∅)
    (hthree : letI : Finite T.Vertex := T.finite
      ∀ f, ((face f) ∩ E).Nonempty →
        3 ≤ ((face f) ∩ (E ∪ E.biUnion (fun v => (Set.toFinite (T.graph.neighborSet v)).toFinset))).card)
    (heuler : edgeCount T.graph + 2 ≤ Nat.card T.Vertex + Fintype.card I)
    (hcount : ∑ f, (face f).card ≤ 2 * edgeCount T.graph)
    (hlarge : 9 * E.card + 6 * P.card < K.card - E.card) (hK : 5 ≤ K.card) :
    ∃ v ∉ E, (∀ f ∈ P, v ∉ face f) ∧ degree T.graph v = 5 ∧ (labels v).ncard = 2 ∧
      (∀ f, v ∈ face f → (face f).card ≤ 5 ∧ Disjoint (face f) E) ∧
      Nonempty (Fan G (T.anchor v) (T.anchor '' (K : Set T.Vertex)) 4) := by
  classical
  let _ : Finite T.Vertex := T.finite
  let _ : Fintype T.Vertex := Fintype.ofFinite T.Vertex
  have hmin : ∀ v, 3 ≤ degree T.graph v := minDegree_of_connected T.threeConnected
  have hmin' (v : T.Vertex) (hv : v ∉ E) : 4 ≤ degree T.graph v := by
    have := hbound v hv
    omega
  have hdeficit (v : T.Vertex) (hv : v ∉ E) (hP : ∀ f ∈ P, v ∉ face f)
      (hd : degree T.graph v < 6) : degree T.graph v = 5 := by
    have := hcover v hv hP hd
    have := hbound v hv
    omega
  have hgriddeg (v : T.Vertex) (hv : v ∈ K \ E) : 7 ≤ degree T.graph v := by
    have ha := (hbound v (Finset.mem_sdiff.1 hv).2).1
    simpa [hgrid v hv] using ha
  have hcredit := hlarge.trans_le (grid_credit_lower_bound (B := T.graph) E K hgriddeg)
  obtain ⟨v, hv, hP, hdeg, hfaces⟩ := exists_unpaid_degree_five_of_euler_bounds T.graph face E P hface hmin hmin'
    hdeficit hthree (by simpa [← Nat.card_eq_fintype_card] using heuler) hcount hcredit
  have hlabels : (labels v).ncard = 2 := by
    have := hcover v hv hP (by omega)
    have := hbound v hv
    omega
  have hvK : v ∉ (K : Set T.Vertex) := by
    intro hk
    have := hgriddeg v (Finset.mem_sdiff.2 ⟨hk, hv⟩)
    omega
  obtain ⟨Q⟩ := four_fan_of_internal_connectivity T.internallyConnected
    (le_of_eq hdeg.symm) (show 5 ≤ (↑K : Set T.Vertex).ncard by simpa using hK) hvK
  have htarget : ∀ w ∈ (K : Set T.Vertex),
      ∃ u ∈ T.model.bag w, u ∈ T.anchor '' (K : Set T.Vertex) :=
    fun w hw => ⟨T.anchor w, T.anchored w, w, hw, rfl⟩
  obtain ⟨F, _⟩ := lift_fan_at_anchor T.model Q (T.singleton_of_retained_neighbours v (hnbr v hv)) htarget
  exact ⟨v, hv, hP, hdeg, hlabels, hfaces, ⟨F⟩⟩

end Paper2.HighTangle
