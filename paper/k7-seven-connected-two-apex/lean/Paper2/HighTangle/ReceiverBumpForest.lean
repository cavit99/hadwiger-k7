module

public import Paper2.HighTangle.ReceiverObstructionForest
public import Paper2.HighTangle.ReceiverAcyclicPaths
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM09

variable {V E I : Type} {G : SimpleGraph V}

private theorem two_selected_neighbours_of_internal_path_vertex [Finite V] {a b x : V}
    (P : G.Walk a b) (hP : P.IsPath) (hx : x ∈ P.support) (hxa : x ≠ a) (hxb : x ≠ b)
    (H : SimpleGraph V) (hle : walkEdgeGraph P ≤ H) : 2 ≤ degree H x := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
  have hi' : i ≤ P.length := by rw [P.length_support] at hi; omega
  have he' : P.getVert i = x := (P.getVert_eq_support_getElem hi').trans he
  have hip : 0 < i := by
    by_contra! h
    have e : i = 0 := by omega
    exact hxa (he'.symm.trans (e.symm ▸ P.getVert_zero))
  have hil : i < P.length := by
    by_contra! h
    have e : i = P.length := by omega
    exact hxb (he'.symm.trans (e.symm ▸ P.getVert_length))
  let y := P.getVert (i - 1)
  let z := P.getVert (i + 1)
  have hyz : y ≠ z := fun e => by
    have hh := hP.getVert_injOn (show i - 1 ≤ P.length by omega)
      (show i + 1 ≤ P.length by omega) e
    omega
  have step (j : ℕ) (hj : j < P.length) : H.Adj (P.getVert j) (P.getVert (j + 1)) := by
    apply hle
    change (fromEdgeSet {e | e ∈ P.edges}).Adj (P.getVert j) (P.getVert (j + 1))
    apply (fromEdgeSet_adj _).2
    exact ⟨(P.mk_mem_edges_iff_exists).2 ⟨j, hj, rfl⟩, (P.adj_getVert_succ hj).ne⟩
  have hsub : ({y, z} : Set V) ⊆ H.neighborSet x := by
    rintro w (rfl | rfl)
    · have e := step (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega, he'] at e
      exact e.symm
    · have e := step i hil
      rw [he'] at e
      exact e
  unfold Paper2.degree
  rw [← ncard_pair hyz]
  exact ncard_le_ncard hsub

/-- Each component of a graph formed by disjoint paths has at most two
leaves. A leaf can only be an original end of its own path. -/
theorem leaves_of_disjoint_path_component [Finite V] {a b : I → V}
    (P : ∀ i, G.Walk (a i) (b i)) (hP : ∀ i, (P i).IsPath)
    (apart : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j))) :
    let H : SimpleGraph V := fromEdgeSet {e | ∃ i, e ∈ (P i).edges}
    ∀ C : H.ConnectedComponent, {x | H.connectedComponentMk x = C ∧ degree H x = 1}.ncard ≤ 2 := by
  classical
  let H : SimpleGraph V := fromEdgeSet {e | ∃ i, e ∈ (P i).edges}
  change ∀ C : H.ConnectedComponent, _
  intro C
  let D := {x | H.connectedComponentMk x = C ∧ degree H x = 1}
  change D.ncard ≤ 2
  have isEnd {x : V} (hx : degree H x = 1) : ∃ i, x ∈ walkVertices (P i) ∧ (x = a i ∨ x = b i) := by
    have hh : 0 < (H.neighborSet x).ncard := by change 0 < degree H x; omega
    obtain ⟨y, he⟩ := (ncard_pos (Set.toFinite _)).1 hh
    change H.Adj x y at he
    have he' := ((fromEdgeSet_adj {e | ∃ i, e ∈ (P i).edges}).1 he).1
    obtain ⟨i, hE⟩ := he'
    have hi : x ∈ walkVertices (P i) := Walk.mem_support_iff_exists_mem_edges.2
      (Or.inr ⟨_, hE, Sym2.mem_mk_left _ _⟩)
    refine ⟨i, hi, ?_⟩
    by_contra hn
    have le : walkEdgeGraph (P i) ≤ H := by
      intro v w h
      have hh := (fromEdgeSet_adj {e | e ∈ (P i).edges}).1 h
      exact (fromEdgeSet_adj _).2 ⟨⟨i, hh.1⟩, hh.2⟩
    have hc := two_selected_neighbours_of_internal_path_vertex (P i) (hP i) hi
      (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h)) H le
    omega
  have stay (i : I) {x y : V} (R : H.Walk x y) (hx : x ∈ walkVertices (P i)) :
      y ∈ walkVertices (P i) := by
    induction R with
    | nil => exact hx
    | @cons u v w e R ih =>
      obtain ⟨j, he⟩ := ((fromEdgeSet_adj {e | ∃ i, e ∈ (P i).edges}).1 e).1
      have hu : u ∈ walkVertices (P j) := Walk.mem_support_iff_exists_mem_edges.2
        (Or.inr ⟨_, he, Sym2.mem_mk_left _ _⟩)
      have hj : j = i := by
        by_contra hn
        exact Set.disjoint_left.1 (apart hn) hu hx
      subst j
      exact ih (Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, he, Sym2.mem_mk_right _ _⟩))
  by_cases hD : D.Nonempty
  · obtain ⟨x, hx⟩ := hD
    obtain ⟨i, hi, _⟩ := isEnd hx.2
    have hsub : D ⊆ ({a i, b i} : Set V) := by
      intro y hy
      obtain ⟨j, hj, hye⟩ := isEnd hy.2
      obtain ⟨W⟩ := ConnectedComponent.exact (hx.1.trans hy.1.symm)
      have hin := stay i W hi
      have hji : j = i := by
        by_contra h
        exact Set.disjoint_left.1 (apart h) hj hin
      exact hji ▸ hye
    exact (ncard_le_ncard hsub).trans (by simpa only [ncard_singleton] using ncard_insert_le (a i) ({b i} : Set V))
  · rw [not_nonempty_iff_eq_empty.1 hD, ncard_empty]
    omega

/-- All disjoint bumps of a registered obstruction give a forest with
the same paths and toes. Each component has at most two leaves. -/
theorem receiver_disjoint_bumps_form_forest [Finite V] {m : ℕ} (S : Society V E)
    (u v : Fin m → V) (P : Fin m → Graph V E) (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (apart : Pairwise fun i j => Disjoint (P i).vertexSet (P j).vertexSet) :
    let a (i : Fin m) : S.G.vertexSet := ⟨u i, S.bar_subset (hP i).1.2.2.1⟩
    let b (i : Fin m) : S.G.vertexSet := ⟨v i, S.bar_subset (hP i).1.2.2.2⟩
    ∃ p : ∀ i, S.G.toSimpleGraph.Walk (a i) (b i),
      (∀ i, (p i).IsPath ∧ a i ≠ b i ∧ Subtype.val '' walkVertices (p i) = (P i).vertexSet) ∧
      (Pairwise fun i j => Disjoint (walkVertices (p i)) (walkVertices (p j))) ∧
      (Pairwise fun i j => Disjoint {e | e ∈ (p i).edges} {e | e ∈ (p j).edges}) ∧
      let H : SimpleGraph S.G.vertexSet := fromEdgeSet {e | ∃ i, e ∈ (p i).edges}
      H.IsAcyclic ∧ ∀ C : H.ConnectedComponent, {x | H.connectedComponentMk x = C ∧ degree H x = 1}.ncard ≤ 2 := by
  dsimp only
  obtain ⟨p, hp, hs, hd, he⟩ := receiver_simple_paths_of_disjoint_bumps S u v P hP apart
  exact ⟨p, fun i => ⟨(hp i).1, (hp i).2, hs i⟩, hd, he,
    disjoint_paths_form_acyclic_graph p (fun i => (hp i).1) hd,
    leaves_of_disjoint_path_component p (fun i => (hp i).1) hd⟩

end Paper2.HighTangle
