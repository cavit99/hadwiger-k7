module

public import Paper2.Basic
import Paper2.ExtBridges.Wagner
import GraphMinor.Minor.Basic
import GraphMinor.Thomason.PotentialMinor
import GraphMinor.Thomason.ContractionMinor
import GraphMinor.Thomason.DensitySubgraphs
import GraphMinor.Thomason.DenseNeighborhood
import GraphMinor.Thomason.NeighborMinor
import GraphMinor.Thomason.CliqueBranchesOfMinor

public section

namespace Paper2.ExtBridges

open GraphMinor SimpleGraph Set

private theorem cliqueMinor_of_isoMinor {V : Type} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ}
    (h : IsIsoMinor (Graph.ofSimpleGraph (clique k)) (Graph.ofSimpleGraph G)) : IsMinor (clique k) G := by
  obtain ⟨T, hconn, hdis, hadj⟩ := Thomason.exists_branches_of_clique_isIsoMinor G h
  refine ⟨⟨fun i => ↑(T i), hconn, fun _ _ hij => Finset.disjoint_coe.mpr (hdis hij), ?_⟩⟩
  exact fun {i j} e => hadj i j e

private theorem edgeCount_eq_card {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : edgeCount G = G.edgeFinset.card := by
  simp only [edgeCount, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']

/-- A counterexample to Mader's density bound has a minor of minimum order
among its counterexamples. That minor has exactly the threshold number of
edges, minimum degree between seven and nine, and at least five common
neighbours at each edge. -/
theorem mader1968a_minimal_counterexample {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 5 ≤ n) (hfree : ¬ HasK7Minor G) (hdense : 5 * n - 15 < edgeCount G) :
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V) (_ : DecidableRel H.Adj)
      (_ : Nonempty V), 6 ≤ Fintype.card V ∧ ¬ HasK7Minor H ∧
      IsIsoMinor (Graph.ofSimpleGraph H) (Graph.ofSimpleGraph G) ∧
      H.edgeFinset.card = 5 * Fintype.card V - 14 ∧
      (∀ (W : Type) (_ : Fintype W) (K : SimpleGraph W) (_ : DecidableRel K.Adj)
        (_ : Nonempty W), 5 ≤ Fintype.card W →
        IsIsoMinor (Graph.ofSimpleGraph K) (Graph.ofSimpleGraph H) →
        5 * Fintype.card W - 14 ≤ K.edgeFinset.card → Fintype.card V ≤ Fintype.card W) ∧
      (∀ u v, H.Adj u v → 5 ≤ (H.commonNeighbors u v).ncard) ∧
      7 ≤ H.minDegree ∧ H.minDegree ≤ 9 := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let f (m : ℕ) := 5 * m - 14
  have hG : f (Fintype.card (Fin n)) ≤ G.edgeFinset.card := by
    rw [Fintype.card_fin, ← edgeCount_eq_card]
    dsimp [f]
    omega
  obtain ⟨V, hV, H, hH, hne, h₅, hminor, hcount, hmin⟩ :=
    Thomason.exists_minimal_potential_minor G f 5 (by simpa using hn) hG
  let := hV
  let := hH
  let := hne
  have h₆ : 6 ≤ Fintype.card V := by
    by_contra! h
    have he : Fintype.card V = 5 := by omega
    have hb := H.card_edgeFinset_le_card_choose_two
    rw [hcount, he] at hb
    exact (by decide : ¬ f 5 ≤ Nat.choose 5 2) hb
  have hfreeH : ¬ HasK7Minor H := by
    rintro ⟨M⟩
    exact hfree (cliqueMinor_of_isoMinor ((minor_of_model M).trans hminor))
  have hminDeg₆ (u : V) : 6 ≤ H.degree u := by
    by_contra! hd
    let W := ({u}ᶜ : Set V)
    have hw : Fintype.card W + 1 = Fintype.card V := Thomason.edgeContraction_card_vertices u
    have hWcount : (H.induce W).edgeFinset.card = H.edgeFinset.card - H.degree u :=
      (H.card_edgeFinset_induce_compl_singleton u).trans (H.card_edgeFinset_deleteIncidenceSet u)
    have hWpos : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    have hWd : f (Fintype.card W) ≤ (H.induce W).edgeFinset.card := by
      rw [hWcount, hcount]
      dsimp only [f]
      omega
    exact (not_le_of_gt (show Fintype.card W < Fintype.card V by omega))
      (hmin W inferInstance _ inferInstance hWpos (by omega)
        (Thomason.isIsoMinor_ofSimpleGraph_induce H _) hWd)
  have hcommon (u v : V) (e : H.Adj u v) : 5 ≤ (H.commonNeighbors u v).ncard := by
    by_contra! hd
    let W := ({v}ᶜ : Set V)
    let J := Thomason.edgeContraction H u v
    have hw : Fintype.card W + 1 = Fintype.card V := Thomason.edgeContraction_card_vertices v
    have hWcount := Thomason.edgeContraction_card_edges H e
    have hcard : (H.neighborFinset v ∩ H.neighborFinset u).card = (H.commonNeighbors u v).ncard := by
      rw [← Set.ncard_coe_finset, Finset.coe_inter, H.coe_neighborFinset, H.coe_neighborFinset,
        SimpleGraph.commonNeighbors_eq, inter_comm]
    rw [hcount, hcard] at hWcount
    have hWd : f (Fintype.card W) ≤ J.edgeFinset.card := by
      dsimp only [f] at hWcount ⊢
      change J.edgeFinset.card + _ + 1 = _ at hWcount
      omega
    exact (not_le_of_gt (show Fintype.card W < Fintype.card V by omega))
      (hmin W inferInstance J inferInstance ⟨⟨u, e.ne⟩⟩ (by omega)
        (Thomason.edgeContraction_isIsoMinor H e) hWd)
  have hminDeg₇ : 7 ≤ H.minDegree := by
    obtain ⟨u, hu⟩ := H.exists_minimal_degree_vertex
    rw [hu]
    by_contra! hd
    have hdu : H.degree u = 6 := by have := hminDeg₆ u; omega
    let J := H.induce (H.neighborSet u)
    have hN : Fintype.card (H.neighborSet u) = 6 := (H.card_neighborSet_eq_degree u).trans hdu
    let b : Fin 6 ≃ H.neighborSet u := (Fintype.equivFinOfCardEq hN).symm
    have hall (x y : H.neighborSet u) (hne' : x ≠ y) : J.Adj x y := by
      have hlower : 5 ≤ J.degree x := by
        rw [Thomason.degree_neighborhood_eq_commonNeighbors]
        exact hcommon u x.val x.property
      have hupper := J.degree_lt_card_verts x
      have he : J.degree x = Fintype.card (H.neighborSet u) - 1 := by omega
      exact (J.degree_eq_card_sub_one x).mp he hne'
    have hb : IsMinor (clique 6) J := by
      refine ⟨⟨fun i => {b i}, fun _ => Connected.of_subsingleton,
        fun i j hij => Set.disjoint_singleton.mpr (fun he => hij (b.injective he)), ?_⟩⟩
      intro i j hij
      exact ⟨b i, rfl, b j, rfl, hall _ _ (fun he => hij (b.injective he))⟩
    exact hfreeH (cliqueMinor_of_isoMinor
      (Thomason.clique_isIsoMinor_of_neighbor_minor H u (minor_of_model hb.some)))
  have hminDeg₉ : H.minDegree ≤ 9 := by
    have hsum : H.minDegree * Fintype.card V ≤ 2 * H.edgeFinset.card := by
      calc
        H.minDegree * Fintype.card V = ∑ _ : V, H.minDegree := by simp [Nat.mul_comm]
        _ ≤ ∑ v : V, H.degree v := Finset.sum_le_sum fun x _ => H.minDegree_le_degree x
        _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
    have he : H.edgeFinset.card < 5 * Fintype.card V := by
      rw [hcount]
      dsimp only [f]
      omega
    by_contra! hd
    have hsum' := (Nat.mul_le_mul_right (Fintype.card V) (show 10 ≤ H.minDegree by omega)).trans hsum
    omega
  exact ⟨V, hV, H, hH, hne, h₆, hfreeH, hminor, hcount, hmin, hcommon, hminDeg₇, hminDeg₉⟩

section Components

variable {V : Type} (G : SimpleGraph V)

/-- The carrier outside the closed neighbourhood of a vertex. -/
def outsideNeighbourhood (u : V) : Set V := (insert u (G.neighborSet u))ᶜ

/-- The vertex set in the host of a component outside a closed neighbourhood. -/
def outsideComponent {u : V} (C : (G.induce (outsideNeighbourhood G u)).ConnectedComponent) :
    Set V := Subtype.val '' C.supp

/-- The external neighbours of a set of vertices. -/
def externalNeighbours (A : Set V) : Set V := {v | v ∉ A ∧ ∃ u ∈ A, G.Adj u v}

private theorem outsideComponent_closed {u : V}
    (C : (G.induce (outsideNeighbourhood G u)).ConnectedComponent)
    {x y : V} (hx : x ∈ outsideComponent G C) (hy : y ∈ outsideNeighbourhood G u)
    (e : G.Adj x y) : y ∈ outsideComponent G C := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact ⟨⟨y, hy⟩, C.mem_supp_of_adj_mem_supp hw e, rfl⟩

private theorem outsideComponent_subset {u : V}
    (C : (G.induce (outsideNeighbourhood G u)).ConnectedComponent) :
    outsideComponent G C ⊆ outsideNeighbourhood G u := by
  rintro _ ⟨w, _, rfl⟩
  exact w.property

private theorem externalNeighbours_subset_neighbourSet {u : V}
    (C : (G.induce (outsideNeighbourhood G u)).ConnectedComponent) :
    externalNeighbours G (outsideComponent G C) ⊆ G.neighborSet u := by
  rintro v ⟨hv, w, hw, he⟩
  have h := outsideComponent_subset G C hw
  have hn : v ∉ outsideNeighbourhood G u := fun h' =>
    hv (outsideComponent_closed G C hw h' he)
  have hv' : v ∈ insert u (G.neighborSet u) := notMem_compl_iff.mp hn
  exact hv'.resolve_left (fun hvu => h (Or.inr (hvu ▸ he.symm)))

private theorem outsideComponent_disjoint {u : V}
    {C D : (G.induce (outsideNeighbourhood G u)).ConnectedComponent} (h : C ≠ D) :
    Disjoint (outsideComponent G C) (outsideComponent G D) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hey⟩
  exact h (ConnectedComponent.eq_of_common_vertex hx (Subtype.ext hey ▸ hy))

/-- The least-component descent in the proof of the (K_7) extremal bound.
The hypotheses on small neighbourhoods are those required by the descent:
few attachments, at most one neighbour with no external adjacency, and
a low-degree vertex in every component. -/
theorem false_of_small_neighbourhood_components [Finite V]
    (hmin : MinDegree G 7) (hsmall : ∃ u, degree G u ≤ 9)
    (hfew : ∀ u, degree G u ≤ 9 →
      ∀ C : (G.induce (outsideNeighbourhood G u)).ConnectedComponent,
        (externalNeighbours G (outsideComponent G C)).ncard ≤ 5)
    (hunique : ∀ u, degree G u ≤ 9 → ∀ x ∈ G.neighborSet u, ∀ y ∈ G.neighborSet u,
      (G.neighborSet x ∩ outsideNeighbourhood G u = ∅) →
      (G.neighborSet y ∩ outsideNeighbourhood G u = ∅) → x = y)
    (hfind : ∀ u, degree G u ≤ 9 →
      ∀ C : (G.induce (outsideNeighbourhood G u)).ConnectedComponent,
        ∃ v ∈ outsideComponent G C, degree G v ≤ 9) : False := by
  classical
  have findAdjacent {u : V} (hu : degree G u ≤ 9) {X : Set V} (hX : 1 < X.ncard)
      (hXN : X ⊆ G.neighborSet u) :
      ∃ x ∈ X, ∃ y ∈ outsideNeighbourhood G u, G.Adj x y := by
    by_contra! hn
    obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard_iff_nontrivial.mp hX)
    have hEmpty (z : V) (hz : z ∈ X) : G.neighborSet z ∩ outsideNeighbourhood G u = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun w hw => hn z hz w hw.2 hw.1)
    exact hxy (hunique u hu x (hXN hx) y (hXN hy) (hEmpty x hx) (hEmpty y hy))
  let P (m : ℕ) := ∃ u, degree G u ≤ 9 ∧
    ∃ C : (G.induce (outsideNeighbourhood G u)).ConnectedComponent, (outsideComponent G C).ncard = m
  have hP : ∃ m, P m := by
    obtain ⟨u, hu⟩ := hsmall
    obtain ⟨_, _, y, hy, _⟩ := findAdjacent hu (show 1 < (G.neighborSet u).ncard from
      lt_of_lt_of_le (by decide) (hmin u)) subset_rfl
    let C := (G.induce (outsideNeighbourhood G u)).connectedComponentMk ⟨y, hy⟩
    exact ⟨(outsideComponent G C).ncard, u, hu, C, rfl⟩
  obtain ⟨u, hu, C, hC⟩ := Nat.find_spec hP
  obtain ⟨v, hvC, hv⟩ := hfind u hu C
  have hvOut : v ∈ outsideNeighbourhood G u := outsideComponent_subset G C hvC
  have huOut : u ∈ outsideNeighbourhood G v := by
    rintro (h | h)
    · exact hvOut (Or.inl h.symm)
    · exact hvOut (Or.inr (show G.Adj v u from h).symm)
  let u₀ : outsideNeighbourhood G v := ⟨u, huOut⟩
  let D := (G.induce (outsideNeighbourhood G v)).connectedComponentMk u₀
  have huD : u ∈ outsideComponent G D := ⟨u₀, (ConnectedComponent.mem_supp_iff D u₀).mpr rfl, rfl⟩
  let N := externalNeighbours G (outsideComponent G D)
  have hN : N.ncard ≤ 5 := hfew v hv D
  have hOutside : 1 < (G.neighborSet v \ N).ncard := by
    have hsize := Set.ncard_le_ncard_sdiff_add_ncard (G.neighborSet v) N
    have hl : 7 ≤ (G.neighborSet v).ncard := hmin v
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := findAdjacent hv hOutside sdiff_subset
  let y₀ : outsideNeighbourhood G v := ⟨y, hy⟩
  let B := (G.induce (outsideNeighbourhood G v)).connectedComponentMk y₀
  have hyB : y ∈ outsideComponent G B := ⟨y₀, (ConnectedComponent.mem_supp_iff B y₀).mpr rfl, rfl⟩
  have hxD : x ∉ outsideComponent G D :=
    fun h => (outsideComponent_subset G D h) (Or.inr hx.1)
  have hBD : B ≠ D := by
    intro he
    exact hx.2 ⟨hxD, y, he ▸ hyB, hxy.symm⟩
  have covered : insert u (G.neighborSet u) ⊆ outsideComponent G D ∪ N := by
    rintro z (rfl | hz)
    · exact Or.inl huD
    · by_cases h : z ∈ outsideComponent G D
      · exact Or.inl h
      · exact Or.inr ⟨h, u, huD, hz⟩
  have hBOut : outsideComponent G B ⊆ outsideNeighbourhood G u := by
    intro z hz hzu
    rcases covered hzu with hm | hm
    · exact Set.disjoint_left.mp (outsideComponent_disjoint G hBD) hz hm
    · exact (outsideComponent_subset G B hz) (Or.inr (externalNeighbours_subset_neighbourSet G D hm))
  have hxOut : x ∈ outsideNeighbourhood G u := by
    intro h
    exact (covered h).elim hxD hx.2
  have hxC := outsideComponent_closed G C hvC hxOut hx.1
  have hyC := outsideComponent_closed G C hxC (hBOut hyB) hxy
  have hBC : outsideComponent G B ⊆ outsideComponent G C := by
    rintro z ⟨w, hw, rfl⟩
    let f : B.toSimpleGraph →g G.induce (outsideNeighbourhood G u) :=
      ⟨fun q => ⟨q.val.val, hBOut ⟨q.val, q.property, rfl⟩⟩, fun e => e⟩
    have hr := (B.connected_toSimpleGraph.preconnected ⟨y₀, (ConnectedComponent.mem_supp_iff B y₀).mpr rfl⟩
      ⟨w, hw⟩).map f
    obtain ⟨r, hrc, he⟩ := hyC
    have hyr : f ⟨y₀, (ConnectedComponent.mem_supp_iff B y₀).mpr rfl⟩ = r := Subtype.ext he.symm
    have hzC : (f ⟨w, hw⟩) ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hrc ⊢
      exact (ConnectedComponent.sound (hyr ▸ hr).symm).trans hrc
    exact ⟨_, hzC, rfl⟩
  have hvNot : v ∉ outsideComponent G B :=
    fun h => (outsideComponent_subset G B h) (Or.inl rfl)
  have hStrict : outsideComponent G B ⊂ outsideComponent G C :=
    ssubset_of_subset_not_subset hBC (fun h => hvNot (h hvC))
  have hm : (outsideComponent G B).ncard < Nat.find hP := hC ▸ Set.ncard_lt_ncard hStrict
  exact Nat.find_min hP hm ⟨v, hv, B, rfl⟩

end Components

/-- A dense interior behind at most five vertices, whose induced graph is
missing at most two edges, already exceeds the (K_7) extremal threshold. -/
private theorem dense_with_small_boundary {V : Type} [Fintype V] (G : SimpleGraph V)
    (S : Set V) (hs : S.ncard ≤ 5) (hne : Sᶜ.Nonempty)
    (hdeg : ∀ v ∉ S, 10 ≤ degree G v)
    (hadj : ∀ v ∈ S, ∃ w ∉ S, G.Adj v w)
    (hbound : S.ncard.choose 2 ≤ edgeCount (G.induce S) + 2) :
    5 * Fintype.card V - 14 ≤ edgeCount G := by
  classical
  let J := G.induce S
  have hboundary (v : S) : J.degree v + 1 ≤ G.degree v.val := by
    let Z := Subtype.val '' J.neighborSet v
    have hsubset : Z ⊆ G.neighborSet v.val := by
      rintro _ ⟨w, hw, rfl⟩
      exact hw
    obtain ⟨w, hw, he⟩ := hadj v.val v.property
    have hlt : Z ⊂ G.neighborSet v.val := ssubset_of_subset_not_subset hsubset (by
      intro hbad
      obtain ⟨a, _, rfl⟩ := hbad he
      exact hw a.property)
    have hn := Set.ncard_lt_ncard hlt
    dsimp only [Z] at hn
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, SimpleGraph.ncard_neighborSet,
      SimpleGraph.ncard_neighborSet] at hn
    exact hn
  have hs' : Fintype.card S = S.ncard := Set.fintypeCard_eq_ncard _
  have hu' : Fintype.card (Sᶜ : Set V) = Sᶜ.ncard := Set.fintypeCard_eq_ncard _
  have hinterior : 10 * Sᶜ.ncard ≤ ∑ v : (Sᶜ : Set V), G.degree v.val := by
    calc
      10 * Sᶜ.ncard = ∑ _ : (Sᶜ : Set V), (10 : ℕ) := by simp [hu', Nat.mul_comm]
      _ ≤ ∑ v : (Sᶜ : Set V), G.degree v.val := Finset.sum_le_sum (fun v _ => by
        simpa only [degree, SimpleGraph.ncard_neighborSet] using hdeg v.val v.property)
  have hbd : 2 * edgeCount J + S.ncard ≤ ∑ v : S, G.degree v.val := by
    have hi := Finset.sum_le_sum (s := (Finset.univ : Finset S)) (fun v _ => hboundary v)
    rwa [Finset.sum_add_distrib, J.sum_degrees_eq_twice_card_edges,
      ← edgeCount_eq_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hs'] at hi
  have hsum : 10 * Sᶜ.ncard + (2 * edgeCount J + S.ncard) ≤ 2 * edgeCount G := by
    calc
      _ = 2 * edgeCount J + S.ncard + 10 * Sᶜ.ncard := by omega
      _ ≤ (∑ v : S, G.degree v.val) + ∑ v : (Sᶜ : Set V), G.degree v.val :=
        Nat.add_le_add hbd hinterior
      _ = ∑ v : V, G.degree v := by
        calc
          _ = ∑ z : S ⊕ (Sᶜ : Set V), G.degree (Equiv.Set.sumCompl S z) := by
            rw [Fintype.sum_sum_type]
            rfl
          _ = _ := Fintype.sum_equiv (Equiv.Set.sumCompl S) _ _ (fun _ => rfl)
      _ = _ := G.sum_degrees_eq_twice_card_edges.trans (by rw [edgeCount_eq_card])
  have hsize : S.ncard + Sᶜ.ncard = Fintype.card V := by
    rw [← hs', ← hu', Fintype.card_compl_set]
    have hle : Fintype.card S ≤ Fintype.card V := Fintype.card_le_of_injective _ Subtype.val_injective
    omega
  have hlarge : 11 ≤ Fintype.card V := by
    obtain ⟨w, hw⟩ := hne
    have hd : 10 ≤ G.degree w := by
      simpa only [degree, SimpleGraph.ncard_neighborSet] using hdeg w hw
    have h := G.degree_lt_card_verts w
    omega
  change S.ncard.choose 2 ≤ edgeCount J + 2 at hbound
  generalize S.ncard = s at *
  interval_cases s <;> simp [Nat.choose] at hbound <;> omega

private theorem induced_add_edge_isMinor {V : Type} {G : SimpleGraph V} {A : Set V}
    {x y : A} {u : V} (hu : u ∉ A) (hxu : G.Adj x.val u) (huy : G.Adj u y.val) :
    IsMinor ((G.induce A) ⊔ SimpleGraph.edge x y) G := by
  classical
  let bag (z : A) : Set V := if z = x then {z.val, u} else {z.val}
  have self (z : A) : z.val ∈ bag z := by
    by_cases h : z = x <;> simp [bag, h]
  have atX : u ∈ bag x := by rw [show bag x = {x.val, u} from ite_eq_left rfl]; simp
  have other {z : A} {w : V} (hw : w ∈ bag z) : w = z.val ∨ (z = x ∧ w = u) := by
    by_cases h : z = x <;> simpa [bag, h] using hw
  refine ⟨⟨bag, ?_, ?_, ?_⟩⟩
  · intro z
    by_cases h : z = x
    · subst z
      rw [show bag x = {x.val, u} from ite_eq_left rfl]
      exact G.induce_pair_connected_of_adj hxu
    · rw [show bag z = {z.val} by simp [bag, h]]
      exact Connected.of_subsingleton
  · intro a b hab
    apply Set.disjoint_left.mpr
    intro w ha hb
    rcases other ha with h | ⟨rfl, rfl⟩ <;> rcases other hb with h' | ⟨hb', hb''⟩
    · exact hab (Subtype.ext (h.symm.trans h'))
    · exact hu (hb'' ▸ h.symm ▸ a.property)
    · exact hu (h'.symm ▸ b.property)
    · exact hab hb'.symm
  · intro a b h
    rcases (show (G.induce A).Adj a b ∨ (SimpleGraph.edge x y).Adj a b from h) with he | he
    · exact ⟨a.val, self a, b.val, self b, he⟩
    · rcases ((SimpleGraph.edge_adj x y a b).mp he).1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a b
        exact ⟨u, atX, y.val, self y, huy⟩
      · subst a b
        exact ⟨y.val, self y, u, atX, huy.symm⟩

set_option maxHeartbeats 800000 in
private theorem smaller_component_has_low_degree {V : Type} [Fintype V] (G : SimpleGraph V)
    (hmin : ∀ (W : Type) (_ : Fintype W) (K : SimpleGraph W) (_ : DecidableRel K.Adj)
      (_ : Nonempty W), 5 ≤ Fintype.card W →
      IsIsoMinor (Graph.ofSimpleGraph K) (Graph.ofSimpleGraph G) →
      5 * Fintype.card W - 14 ≤ K.edgeFinset.card → Fintype.card V ≤ Fintype.card W)
    {u : V} (C : (G.induce (outsideNeighbourhood G u)).ConnectedComponent)
    (hs : (externalNeighbours G (outsideComponent G C)).ncard ≤ 5)
    (he : (externalNeighbours G (outsideComponent G C)).ncard.choose 2 ≤
      edgeCount (G.induce (externalNeighbours G (outsideComponent G C))) + 3) :
    ∃ v ∈ outsideComponent G C, degree G v ≤ 9 := by
  classical
  by_contra! h
  let T := outsideComponent G C
  let S := externalNeighbours G T
  let A := T ∪ S
  let B : Set A := Subtype.val ⁻¹' S
  have hDis : Disjoint T S := Set.disjoint_left.mpr (fun _ ht hS => hS.1 ht)
  have hsub : S ⊆ G.neighborSet u := externalNeighbours_subset_neighbourSet G C
  have hu : u ∉ A := fun hu => hu.elim
    (fun ht => (outsideComponent_subset G C ht) (Or.inl rfl))
    (fun hS => G.irrefl (hsub hS))
  have hOrd : Fintype.card A < Fintype.card V := by
    rw [Set.fintypeCard_eq_ncard, ← Nat.card_eq_fintype_card]
    exact Set.ncard_lt_card (fun hA => hu (hA.symm ▸ mem_univ u))
  let e : S ≃ B := {
    toFun := fun v => ⟨⟨v.val, Or.inr v.property⟩, v.property⟩
    invFun := fun v => ⟨v.val.val, v.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have hB : B.ncard = S.ncard := by
    rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
    exact (Fintype.card_congr e).symm
  let J := G.induce A
  let φ : (G.induce S) ≃g J.induce B := ⟨e, Iff.rfl⟩
  have heq : edgeCount (J.induce B) = edgeCount (G.induce S) := by
    rw [edgeCount_eq_card, edgeCount_eq_card]
    exact φ.card_edgeFinset_eq.symm
  have extension :
      ∃ K : SimpleGraph A, J ≤ K ∧
        IsIsoMinor (Graph.ofSimpleGraph K) (Graph.ofSimpleGraph G) ∧
        B.ncard.choose 2 ≤ edgeCount (K.induce B) + 2 := by
    by_cases hclique : ∀ x y : S, x ≠ y → G.Adj x.val y.val
    · have htop : G.induce S = ⊤ := le_antisymm le_top (fun _ _ he' => hclique _ _ he')
      refine ⟨J, le_rfl, Thomason.isIsoMinor_ofSimpleGraph_induce G A, ?_⟩
      rw [hB, heq, htop, edgeCount_eq_card, card_edgeFinset_top_eq_card_choose_two,
        Set.fintypeCard_eq_ncard]
      omega
    · push Not at hclique
      obtain ⟨x, y, hxy, hn⟩ := hclique
      let a := (e x).val
      let b := (e y).val
      let K := J ⊔ SimpleGraph.edge a b
      have hJK : J ≤ K := le_sup_left
      have hlt : J.induce B < K.induce B := by
        apply lt_of_le_not_ge (fun _ _ he' => hJK he')
        intro hl
        apply hn (hl (v := e x) (w := e y) ?_)
        exact Or.inr ((SimpleGraph.edge_adj a b a b).mpr
          ⟨Or.inl ⟨rfl, rfl⟩, fun h' => hxy (Subtype.ext (congrArg (Subtype.val : A → V) h'))⟩)
      have hcount := Finset.card_lt_card (SimpleGraph.edgeFinset_strict_mono hlt)
      rw [← edgeCount_eq_card, ← edgeCount_eq_card, heq] at hcount
      have hge : B.ncard.choose 2 ≤ edgeCount (K.induce B) + 2 := by
        rw [hB]
        change S.ncard.choose 2 ≤ edgeCount (G.induce S) + 3 at he
        omega
      exact ⟨K, hJK, minor_of_model (induced_add_edge_isMinor hu
        (show G.Adj a.val u from (hsub x.property).symm)
        (show G.Adj u b.val from hsub y.property)).some, hge⟩
  obtain ⟨K, hJK, hminor, hbd⟩ := extension
  have hT {v : A} (hv : v ∉ B) : v.val ∈ T := v.property.resolve_right hv
  have hdegree (v : A) (hv : v ∉ B) : 10 ≤ degree K v := by
    have hneighbors : G.neighborSet v.val ⊆ A := by
      intro w hw
      by_cases hwT : w ∈ T
      · exact Or.inl hwT
      · exact Or.inr ⟨hwT, v.val, hT hv, hw⟩
    let f (w : G.neighborSet v.val) : K.neighborSet v :=
      ⟨⟨w.val, hneighbors w.property⟩, hJK w.property⟩
    have hf : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun z => z.val.val) he)
    have hle := Nat.card_le_card_of_injective f hf
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle
    exact (Nat.succ_le_of_lt (h v.val (hT hv))).trans hle
  have hadj (v : A) (hv : v ∈ B) : ∃ w ∉ B, K.Adj v w := by
    obtain ⟨_, w, hw, he'⟩ := (show v.val ∈ S from hv)
    exact ⟨⟨w, Or.inl hw⟩, fun hm => Set.disjoint_left.mp hDis hw hm, hJK he'.symm⟩
  obtain ⟨w, hw⟩ := C.nonempty_supp
  have hwT : w.val ∈ T := ⟨w, hw, rfl⟩
  let w₀ : A := ⟨w.val, Or.inl hwT⟩
  have hwB : w₀ ∉ B := fun hm => Set.disjoint_left.mp hDis hwT hm
  have h₅ : 5 ≤ Fintype.card A := by
    have hwdeg := hdegree w₀ hwB
    dsimp only [degree] at hwdeg
    rw [SimpleGraph.ncard_neighborSet] at hwdeg
    have hUpper := K.degree_lt_card_verts w₀
    omega
  have hK := dense_with_small_boundary K B (hB ▸ hs) ⟨w₀, hwB⟩ hdegree hadj hbd
  rw [edgeCount_eq_card] at hK
  exact hOrd.not_ge (hmin A inferInstance K inferInstance ⟨w₀⟩ h₅ hminor hK)

/-- Add two nonadjacent vertices. The first sees the whole original graph
and the second sees precisely the specified attachment set. -/
@[expose] def addNeighbourhoodAttachments {W : Type} (J : SimpleGraph W) (S : Set W) :
    SimpleGraph (W ⊕ Bool) where
  Adj
    | .inl x, .inl y => J.Adj x y
    | .inl x, .inr b | .inr b, .inl x => b = false ∨ x ∈ S
    | .inr _, .inr _ => False
  symm.symm := by
    intro a b e
    rcases a with a | a <;> rcases b with b | b
    · exact (show J.Adj a b from e).symm
    · exact e
    · exact e
    · exact e
  loopless.irrefl := by
    intro a
    cases a <;> first | exact J.loopless.irrefl _ | exact id

private theorem connected_outsideComponent {V : Type} (G : SimpleGraph V) {u : V}
    (C : (G.induce (outsideNeighbourhood G u)).ConnectedComponent) :
    (G.induce (outsideComponent G C)).Connected := by
  let f : C.toSimpleGraph →g G.induce (outsideComponent G C) :=
    ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun e => e⟩
  apply C.connected_toSimpleGraph.map f
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

private theorem attachmentGraph_isMinor {V : Type} (G : SimpleGraph V) {u : V}
    (C : (G.induce (outsideNeighbourhood G u)).ConnectedComponent) :
    IsMinor
      (addNeighbourhoodAttachments (G.induce (G.neighborSet u))
        (Subtype.val ⁻¹' externalNeighbours G (outsideComponent G C))) G := by
  let T := outsideComponent G C
  let B : G.neighborSet u ⊕ Bool → Set V
    | .inl x => {x.val}
    | .inr false => {u}
    | .inr true => T
  have hu : u ∉ T := fun h => (outsideComponent_subset G C h) (Or.inl rfl)
  have hd (x : G.neighborSet u) : x.val ∉ T :=
    fun h => (outsideComponent_subset G C h) (Or.inr x.property)
  refine ⟨⟨B, ?_, ?_, ?_⟩⟩
  · intro a
    rcases a with x | b
    · exact Connected.of_subsingleton
    · cases b
      · exact Connected.of_subsingleton
      · exact connected_outsideComponent G C
  · intro a b h
    rcases a with x | a <;> rcases b with y | b
    · exact Set.disjoint_singleton.mpr (fun he => h (congrArg Sum.inl (Subtype.ext he)))
    · cases b
      · exact Set.disjoint_singleton.mpr x.property.ne.symm
      · exact Set.disjoint_singleton_left.mpr (hd x)
    · cases a
      · exact Set.disjoint_singleton.mpr y.property.ne
      · exact Set.disjoint_singleton_right.mpr (hd y)
    · cases a <;> cases b
      · exact (h rfl).elim
      · exact Set.disjoint_singleton_left.mpr hu
      · exact Set.disjoint_singleton_right.mpr hu
      · exact (h rfl).elim
  · intro a b e
    rcases a with x | a <;> rcases b with y | b
    · exact ⟨x.val, rfl, y.val, rfl, e⟩
    · cases b
      · exact ⟨x.val, rfl, u, rfl, x.property.symm⟩
      · obtain ⟨_, w, hw, he⟩ := e.resolve_left (by decide)
        exact ⟨x.val, rfl, w, hw, he.symm⟩
    · cases a
      · exact ⟨u, rfl, y.val, rfl, y.property⟩
      · obtain ⟨_, w, hw, he⟩ := e.resolve_left (by decide)
        exact ⟨w, hw, y.val, rfl, he⟩
    · exact e.elim

private theorem codegree_in_neighbourhood {V : Type} [Finite V] (G : SimpleGraph V)
    (hcommon : ∀ x y, G.Adj x y → 5 ≤ (G.commonNeighbors x y).ncard)
    (u : V) (x y : G.neighborSet u)
    (hx : G.neighborSet x.val ∩ outsideNeighbourhood G u = ∅)
    (hxy : (G.induce (G.neighborSet u)).Adj x y) :
    4 ≤ ((G.induce (G.neighborSet u)).commonNeighbors x y).ncard := by
  let J := G.induce (G.neighborSet u)
  let S := Subtype.val '' J.commonNeighbors x y
  have hsub : G.commonNeighbors x.val y.val ⊆ insert u S := by
    intro w hw
    by_cases h : w = u
    · exact Or.inl h
    · have hn : w ∈ G.neighborSet u := by
        by_contra! h'
        have hmem : w ∈ G.neighborSet x.val ∩ outsideNeighbourhood G u :=
          ⟨hw.1, fun hw' => hw'.elim h h'⟩
        rw [hx] at hmem
        exact hmem
      exact Or.inr ⟨⟨w, hn⟩, hw, rfl⟩
  have hcount :=
    (hcommon x.val y.val hxy).trans ((Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le u S))
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hcount
  exact (by omega : 4 ≤ (J.commonNeighbors x y).ncard)

/-- The two local assertions about graphs of order seven through nine used
in the minimum-counterexample proof of the extremal bound. -/
@[expose] def MaderNeighbourhoodTests : Prop :=
  ∀ {W : Type} [Fintype W] (J : SimpleGraph W), 7 ≤ Fintype.card W → Fintype.card W ≤ 9 →
    MinDegree J 5 → (¬ IsMinor (clique 6) J) →
    (∀ x y, (∀ z, J.Adj x z → 4 ≤ (J.commonNeighbors x z).ncard) →
      (∀ z, J.Adj y z → 4 ≤ (J.commonNeighbors y z).ncard) → x = y) ∧
    (∀ S : Set W, ¬ HasK7Minor (addNeighbourhoodAttachments J S) →
      S.ncard ≤ 5 ∧ S.ncard.choose 2 ≤ edgeCount (J.induce S) + 3)

/-- The proof of the extremal bound reduces to the two finite neighbourhood
tests. The minimum-order hypothesis is reapplied only to a proved proper
minor on a component and its external neighbours. -/
theorem mader1968a_of_neighbourhoodTests (tests : MaderNeighbourhoodTests) {n : ℕ}
    (G : SimpleGraph (Fin n)) (hn : 5 ≤ n) (hfree : ¬ HasK7Minor G) :
    edgeCount G ≤ 5 * n - 15 := by
  classical
  by_contra! h
  obtain ⟨V, hV, H, hH, hne, _, hfreeH, _, _, hminimal, hcommon, hmin, hmax⟩ :=
    mader1968a_minimal_counterexample G hn hfree h
  let := hV
  let := hH
  let := hne
  have hdeg : MinDegree H 7 := by
    intro u
    simpa only [degree, ncard_neighborSet] using hmin.trans (H.minDegree_le_degree u)
  have hsmall : ∃ u, degree H u ≤ 9 := by
    obtain ⟨u, hu⟩ := H.exists_minimal_degree_vertex
    exact ⟨u, by simpa only [hu, degree, ncard_neighborSet] using hmax⟩
  have localConditions (u : V) (hu : degree H u ≤ 9) :
      let J := H.induce (H.neighborSet u)
      (∀ x y, (∀ z, J.Adj x z → 4 ≤ (J.commonNeighbors x z).ncard) →
        (∀ z, J.Adj y z → 4 ≤ (J.commonNeighbors y z).ncard) → x = y) ∧
      (∀ S : Set (H.neighborSet u), ¬ HasK7Minor (addNeighbourhoodAttachments J S) →
        S.ncard ≤ 5 ∧ S.ncard.choose 2 ≤ edgeCount (J.induce S) + 3) := by
    rw [degree, ncard_neighborSet] at hu
    have hlow := hdeg u
    rw [degree, ncard_neighborSet] at hlow
    let J := H.induce (H.neighborSet u)
    apply tests J (by rw [H.card_neighborSet_eq_degree]; exact hlow)
      (by rw [H.card_neighborSet_eq_degree]; exact hu)
    · intro x
      rw [degree, ncard_neighborSet, Thomason.degree_neighborhood_eq_commonNeighbors]
      exact hcommon u x.val x.property
    · rintro ⟨M⟩
      exact hfreeH (cliqueMinor_of_isoMinor
        (Thomason.clique_isIsoMinor_of_neighbor_minor H u (minor_of_model M)))
  have hboundary (u : V) (hu : degree H u ≤ 9)
      (C : (H.induce (outsideNeighbourhood H u)).ConnectedComponent) :
      let S := externalNeighbours H (outsideComponent H C)
      S.ncard ≤ 5 ∧ S.ncard.choose 2 ≤ edgeCount (H.induce S) + 3 := by
    let S := externalNeighbours H (outsideComponent H C)
    let T : Set (H.neighborSet u) := Subtype.val ⁻¹' S
    have hm := attachmentGraph_isMinor H C
    have hfreeT : ¬ HasK7Minor (addNeighbourhoodAttachments (H.induce (H.neighborSet u)) T) := by
      rintro ⟨M⟩
      exact hfreeH (cliqueMinor_of_isoMinor ((minor_of_model M).trans (minor_of_model hm.some)))
    obtain ⟨hc, he⟩ := (localConditions u hu).2 T hfreeT
    let e : T ≃ S := {
      toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, externalNeighbours_subset_neighbourSet H C x.property⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    let φ : ((H.induce (H.neighborSet u)).induce T) ≃g H.induce S := ⟨e, Iff.rfl⟩
    have hn : T.ncard = S.ncard := (Set.fintypeCard_eq_ncard _).symm.trans
      ((Fintype.card_congr e).trans (Set.fintypeCard_eq_ncard _))
    have heq : edgeCount ((H.induce (H.neighborSet u)).induce T) = edgeCount (H.induce S) := by
      rw [edgeCount_eq_card, edgeCount_eq_card]
      exact φ.card_edgeFinset_eq
    rw [hn] at hc
    rw [hn, heq] at he
    exact ⟨hc, he⟩
  apply false_of_small_neighbourhood_components H hdeg hsmall (fun u hu C => (hboundary u hu C).1)
  · intro u hu x hx y hy hX hY
    have hxy := (localConditions u hu).1 ⟨x, hx⟩ ⟨y, hy⟩
      (fun z hz => codegree_in_neighbourhood H hcommon u ⟨x, hx⟩ z hX hz)
      (fun z hz => codegree_in_neighbourhood H hcommon u ⟨y, hy⟩ z hY hz)
    exact congrArg Subtype.val hxy
  · intro u hu C
    exact smaller_component_has_low_degree H hminimal C (hboundary u hu C).1 (hboundary u hu C).2

end Paper2.ExtBridges
