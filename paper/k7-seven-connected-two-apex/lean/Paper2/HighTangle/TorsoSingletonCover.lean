module

public import Paper2.HighTangle.TorsoFaces
public import Paper2.HighTangle.PlaneShortStar
public import Paper2.HighTangle.MarkedMinor

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 Set SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {B : SimpleGraph W}

private theorem exists_neighbour_subset (A : Finset V) (v : V) (k : ℕ)
    (h : k ≤ {a ∈ (A : Set V) | G.Adj a v}.ncard) :
    ∃ L ∈ A.powersetCard k, ∀ a ∈ L, G.Adj a v := by
  classical
  let U := A.filter (fun a => G.Adj a v)
  have hU : (U : Set V) = {a ∈ (A : Set V) | G.Adj a v} := by
    ext a
    simp [U]
  have hk : k ≤ U.card := calc
    k ≤ {a ∈ (A : Set V) | G.Adj a v}.ncard := h
    _ = U.card := by rw [← hU, ncard_coe_finset]
  obtain ⟨L, hLU, hL⟩ := Finset.exists_subset_card_eq hk
  have hp : L ∈ A.powersetCard k := Finset.mem_powersetCard.2 ⟨hLU.trans (Finset.filter_subset _ _), hL⟩
  exact ⟨L, hp, fun a ha => (Finset.mem_filter.1 (hLU ha)).2⟩

/-- Vertices seeing four or more apices are bounded by the sum of the
common-neighbour bounds for the four-element subsets. -/
theorem at_least_four_apex_neighbours_bound [Finite V] (hc : IsSevenConnected G)
    (hfree : ¬ HasK7Minor G) (A : Finset V) :
    {v | 4 ≤ {a ∈ (A : Set V) | G.Adj a v}.ncard}.ncard ≤ 97 * A.card.choose 4 := by
  classical
  let I := {L : Finset V // L ∈ A.powersetCard 4}
  let Z (L : I) : Set V := {v | ∀ a ∈ L.val, G.Adj a v}
  have hZ (L : I) : (Z L).ncard ≤ 97 := by
    have hL : L.val.card = 4 := (Finset.mem_powersetCard.1 L.property).2
    obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (by simp [hL] : Fintype.card (Fin 4) ≤ L.val.card)
    exact (ncard_le_ncard (show Z L ⊆ {v | ∀ i, G.Adj (f i) v} from
      fun v hv i => hv (f i) (hf ⟨i, rfl⟩))).trans (four_common_neighbours_le hc hfree f)
  have hcover : {v | 4 ≤ {a ∈ (A : Set V) | G.Adj a v}.ncard} ⊆ ⋃ L, Z L := by
    intro v hv
    obtain ⟨L, hL, h⟩ := exists_neighbour_subset A v 4 hv
    exact mem_iUnion.2 ⟨⟨L, hL⟩, h⟩
  calc
    _ ≤ (⋃ L, Z L).ncard := ncard_le_ncard hcover
    _ ≤ ∑ L, (Z L).ncard := ncard_iUnion_le_of_fintype Z
    _ ≤ ∑ _L : I, 97 := Finset.sum_le_sum (fun L _ => hZ L)
    _ = 97 * A.card.choose 4 := by simp [I, Nat.mul_comm]

/-- Assemble the singleton-triple facial cover simultaneously for all
apex triples. This includes the degree-based bound on the incident faces
in the fixed torso drawing. -/
theorem facial_cover_of_reserved_singleton_triples [Finite V] [Finite W]
    (fmw : FMW2013_9) (φ : PlaneEmbedding B univ) (hc : IsKConnected 3 B) (hfree : ¬ HasK7Minor G)
    (M : MinorModel B G) (anchor : W → V) (ha : ∀ v, anchor v ∈ M.bag v)
    (A U R : Finset V) (hAR : Disjoint A R)
    (hAM : ∀ a ∈ A, ∀ v, a ∉ M.bag v) (hRM : ∀ z ∈ R, ∀ v, z ∉ M.bag v)
    (reserved : ∀ L ∈ A.powersetCard 3, ∀ v ∈ U, v ∉ R → (∀ a ∈ L, G.Adj a v) →
      ∃ e : Fin 2 ↪ V, ∀ i, e i ∈ R ∧ ∀ a ∈ L, G.Adj a (e i))
    (C : Finset W) (d : ℕ)
    (hC : ∀ v ∈ C, anchor v ∈ U ∧ anchor v ∉ R ∧ degree B v ≤ d) :
    ∃ P : Finset (Set ℂ), (P : Set (Set ℂ)) ⊆ φ.faces ∧ P.card ≤ 3 * d * A.card.choose 3 ∧
      ∀ v ∈ C, 3 ≤ {a ∈ (A : Set V) | G.Adj a (anchor v)}.ncard →
        ∃ q ∈ P, φ.pt v ∈ frontier q := by
  classical
  let I := {L : Finset V // L ∈ A.powersetCard 3}
  obtain ⟨F, hF, _⟩ := plane_face_cycles_of_three_connected φ hc
  have hin (v : W) (hv : v ∈ C) : (incidentFaces φ v).Finite ∧
      (incidentFaces φ v).Nonempty ∧ (incidentFaces φ v).ncard ≤ d := by
    have hfinite := (hF ▸ F.finite_toSet : φ.faces.Finite).subset (show incidentFaces φ v ⊆ φ.faces from fun _ h => h.1)
    have hcount : (incidentFaces φ v).ncard = degree B v := (rooted_plane_face_cycles_and_degree φ v hc).1
    have hmin := minDegree_of_connected hc v
    refine ⟨hfinite, (ncard_pos hfinite).1 (by omega), hcount.trans_le (hC v hv).2.2⟩
  let cand (L : I) := C.filter (fun v => ∀ a ∈ L.val, G.Adj a (anchor v))
  have cover (L : I) : ∃ P : Finset (Set ℂ), (P : Set (Set ℂ)) ⊆ φ.faces ∧ P.card ≤ 3 * d ∧
      ∀ v ∈ cand L, ∃ q ∈ P, φ.pt v ∈ frontier q := by
    by_cases h : (cand L).Nonempty
    · obtain ⟨v, hv⟩ := h
      obtain ⟨hvC, hvAdj⟩ := Finset.mem_filter.1 hv
      obtain ⟨e, he⟩ := reserved L.val L.2 (anchor v) (hC v hvC).1 (hC v hvC).2.1 hvAdj
      have hL : L.val.card = 3 := (Finset.mem_powersetCard.1 L.2).2
      have hLA : L.val ⊆ A := (Finset.mem_powersetCard.1 L.2).1
      obtain ⟨r, hr⟩ := Function.Embedding.exists_of_card_le_finset (by simp [hL] : Fintype.card (Fin 3) ≤ L.val.card)
      have hrL (i : Fin 3) : r i ∈ L.val := hr ⟨i, rfl⟩
      have hconn (i : Fin 2) : (G.induce ({e i} : Set V)).Connected := by
        refine (connected_iff_exists_forall_reachable _).2 ⟨⟨e i, rfl⟩, ?_⟩
        rintro ⟨w, hw⟩
        obtain rfl := Set.mem_singleton_iff.1 hw
        exact Reachable.rfl
      refine facial_cover_of_reserved_triple fmw φ hc hfree M anchor ha r (fun i => {e i}) hconn
        (fun _ _ h => disjoint_singleton.2 (e.injective.ne h)) ?_ ?_ ?_ ?_ (cand L) d ?_ ?_
      · intro i j hij
        exact Finset.disjoint_left.1 hAR (hLA (hrL i)) ((mem_singleton_iff.1 hij).symm ▸ (he j).1)
      · intro i w
        exact Set.disjoint_left.2 fun z hz hzw => hRM z ((mem_singleton_iff.1 hz).symm ▸ (he i).1) w hzw
      · exact fun i v => hAM (r i) (hLA (hrL i)) v
      · exact fun i j => ⟨e j, rfl, (he j).2 _ (hrL i)⟩
      · exact fun v hv i => (Finset.mem_filter.1 hv).2 _ (hrL i)
      · exact fun v hv => hin v (Finset.mem_filter.1 hv).1
    · exact ⟨∅, by simp, by simp, fun v hv => (h ⟨v, hv⟩).elim⟩
  choose P hP hcP hcover using cover
  let Q := (Finset.univ : Finset I).biUnion P
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨L, _, hr⟩ := Finset.mem_biUnion.1 hq
    exact hP L hr
  · calc
      Q.card ≤ ∑ L : I, (P L).card := Finset.card_biUnion_le
      _ ≤ ∑ _L : I, 3 * d := Finset.sum_le_sum (fun L _ => hcP L)
      _ = 3 * d * A.card.choose 3 := by simp [I, Nat.mul_comm]
  · intro v hv h
    obtain ⟨L, hL, hAdj⟩ := exists_neighbour_subset A (anchor v) 3 h
    let l : I := ⟨L, hL⟩
    obtain ⟨q, hq, hqv⟩ := hcover l v (Finset.mem_filter.2 ⟨hv, hAdj⟩)
    exact ⟨q, Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hq⟩, hqv⟩

end Paper2.HighTangle
