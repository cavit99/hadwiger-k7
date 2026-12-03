module

public import Paper2.ExtLinkages.CapGluing
public import GraphMinor.GM03.Section4d
import Paper2.ExtLinkages.SubdivisionMinor

/-! A rooted ring-grid model from ordered ring pieces and the intervening
radial walks. The construction retains the inner ends and records the
support needed to check disjointness from a cap. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor GraphMinor.GM03 GraphMinor.GM09 GraphMinor.Surface

private theorem adj_of_labelled_link {V : Type} {G : SimpleGraph V}
    {H : Graph V (Sym2 V)} (hH : H ≤ Graph.ofSimpleGraph G)
    {e : Sym2 V} {x y : V} (he : H.IsLink e x y) : G.Adj x y := by
  have hh := he.mono hH
  rw [Graph.ofSimpleGraph_isLink] at hh
  obtain ⟨rfl, h⟩ := hh
  exact h

/-- A combed nest with ordered ring pieces carries a ring-grid model whose
inner bags contain the corresponding rail ends. Every bag lies in the
original union of the rings and rails. -/
theorem rooted_ring_grid_of_ordered_nest
    {V : Type} {G : SimpleGraph V} {H : Graph V (Sym2 V)} (hH : H ≤ Graph.ofSimpleGraph G)
    {D : PlanarDrawing H} {r s : ℕ} {hs : 0 < s}
    {C : Fin s → Graph V (Sym2 V)} {P : Fin r → Graph V (Sym2 V)}
    (hC : IsNestedCircuitSeq D s C)
    (hP : Pairwise fun i j => Disjoint V(P i) V(P j))
    (A : OrderedNestedCylinderData D r s hs C P) :
    ∃ R : MinorModel (ringGrid s r) G,
      (∀ i : Fin r, A.b (A.σ i) ∈ R.bag (toLex (⟨0, hs⟩, i))) ∧
      ∀ k, R.bag k ⊆ (⋃ j, V(C j)) ∪ (⋃ i, V(P i)) := by
  classical
  obtain ⟨hK, hKconn, hKd, _, _, hCe⟩ :=
    A.circlePieces_of_emb hC id Function.injective_id (fun j => (hC.1 j).1)
  let C₀ := A.K_circ
  let left (m : Fin (s - 1)) : Fin s := ⟨m, by omega⟩
  let right (m : Fin (s - 1)) : Fin s := ⟨m.val + 1, by omega⟩
  let u (i : Fin r) (m : Fin (s - 1)) := A.y (A.σ i) (left m)
  let v (i : Fin r) (m : Fin (s - 1)) := A.x (A.σ i) (right m)
  let W (i : Fin r) (m : Fin (s - 1)) := A.R_adj (A.σ i) m
  have hu (i) (m) : u i m ∈ V(C₀ i (left m)) :=
    A.inter_sub_K_circ i (left m) (A.mem_mid_V_ends (A.σ i) (left m)).2
  have hv (i) (m) : v i m ∈ V(C₀ i (right m)) :=
    A.inter_sub_K_circ i (right m) (A.mem_mid_V_ends (A.σ i) (right m)).1
  have hx (i) (m) : u i m ≠ v i m := fun e =>
    Set.disjoint_left.mp (hKd (fun e' => by
      have h := congrArg (fun p => p.2.val) e'
      change m.val = m.val + 1 at h
      omega))
      (hu i m) (e ▸ hv i m)
  have hsplit (i : Fin r) (m : Fin (s - 1)) :
      ∃ (z : V) (e : Sym2 V) (h : H.IsLink e (u i m) z) (T : GraphWalk H z (v i m)),
      W i m = .cons h T := walk_cons_of_ne (W i m) (hx i m)
  choose z e he T hT using hsplit
  have hTW (i) (m) : (T i m).support ⊆ (W i m).support := by
    rw [hT i m]
    exact fun _ h => List.mem_cons_of_mem _ h
  have hnot (i) (m) : u i m ∉ (T i m).support := by
    have h := A.R_adj_simple (A.σ i) m
    change (W i m).support.Nodup at h
    rw [hT i m] at h
    exact (List.nodup_cons.mp h).1
  have hWP {i m q} (h : q ∈ (W i m).support) : q ∈ V(P (A.σ i)) := by
    rw [A.P_V, mem_ofPred_eq, A.W_split _ (left m), A.R_adj_spec _ m,
      GraphWalk.mem_support_append, GraphWalk.mem_support_append, GraphWalk.mem_support_append]
    exact Or.inr (Or.inr (Or.inl h))
  have hCK (i j) : V(C₀ i j) ⊆ V(C j) :=
    ((A.K_circ_le i j).trans deleteEdges_le).vertexSet_mono
  let B (i : Fin r) (j : Fin s) : Set V :=
    V(C₀ i j) ∪ {q | ∃ m, right m = j ∧ q ∈ (T i m).support}
  have hTbag (i m) : {q | q ∈ (T i m).support} ⊆ B i (right m) := fun _ h =>
    Or.inr ⟨m, rfl, h⟩
  have hRight : Function.Injective right := by
    intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    change i.val + 1 = j.val + 1 at he
    omega
  have conn (i j) : (G.induce (B i j)).Connected := by
    have hk := connected_induced_of_graphConnected ((hK i j).trans hH) (hKconn i j)
    by_cases hj : j ∈ range right
    · obtain ⟨m, rfl⟩ := hj
      have hB : B i (right m) = V(C₀ i (right m)) ∪ V(walkSubgraph (T i m)) := by
        rw [vertexSet_walkSubgraph]
        apply congrArg (fun X : Set V => V(C₀ i (right m)) ∪ X)
        ext x
        exact ⟨fun ⟨n, hn, hx⟩ => hRight hn ▸ hx, fun hx => ⟨m, rfl, hx⟩⟩
      rw [hB]
      have ht := connected_induced_of_graphConnected ((walkSubgraph_le (T i m)).trans hH)
        (graphConnected_walkSubgraph (T i m))
      exact G.induce_union_connected hk.preconnected ht.preconnected
        ⟨v i m, hv i m, (vertexSet_walkSubgraph (T i m)).symm ▸ (T i m).end_mem_support⟩
    · have hB : B i j = V(C₀ i j) :=
        union_eq_left.mpr (fun _ ⟨m, hm, _⟩ => (hj ⟨m, hm⟩).elim)
      exact hB.symm ▸ hk
  have hmix {i k : Fin r} {m : Fin (s - 1)} {j : Fin s} {q : V}
      (hTq : q ∈ (T i m).support) (hKq : q ∈ V(C₀ k j)) : (i, right m) = (k, j) := by
    rcases A.R_adj_inter_C hC (A.σ i) m j (hTW i m hTq) (hCK k j hKq) with ⟨_, hqu⟩ | ⟨hj, hqv⟩
    · change q = u i m at hqu
      subst q
      exact (hnot i m hTq).elim
    · change j = right m at hj
      change q = v i m at hqv
      subst j
      subst q
      by_contra hn
      exact Set.disjoint_left.mp (hKd hn) (hv i m) hKq
  have dis {i k : Fin r} {j l : Fin s} (hne : (i, j) ≠ (k, l)) :
      Disjoint (B i j) (B k l) := by
    refine Set.disjoint_left.mpr ?_
    rintro q (hq | ⟨m, rfl, hq⟩) (hq' | ⟨n, rfl, hq'⟩)
    · exact Set.disjoint_left.mp (hKd hne) hq hq'
    · exact hne (hmix hq' hq).symm
    · exact hne (hmix hq hq')
    · by_cases hik : i = k
      · subst k
        have hmn : m ≠ n := fun e => hne (by subst n; rfl)
        rcases lt_or_gt_of_ne hmn with hlt | hlt
        · have hx := (A.R_adj_inter hC (A.σ i) hlt (hTW i m hq) (hTW i n hq')).2.2
          change q = u i n at hx
          exact hnot i n (hx ▸ hq')
        · have hx := (A.R_adj_inter hC (A.σ i) hlt (hTW i n hq') (hTW i m hq)).2.2
          change q = u i m at hx
          exact hnot i m (hx ▸ hq)
      · exact Set.disjoint_left.mp (hP (A.σ.injective.ne hik)) (hWP (hTW i m hq)) (hWP (hTW k n hq'))
  let R : MinorModel (ringGrid s r) G := {
    bag := fun k => B (ofLex k).2 (ofLex k).1.rev
    connected := fun k => conn (ofLex k).2 (ofLex k).1.rev
    disjoint := fun a b hab => dis (fun h => hab (ofLex.injective
      (Prod.ext (Fin.rev_injective (congrArg Prod.snd h)) (congrArg Prod.fst h))))
    contact := by
      intro a b h
      let meets (a b : CylinderCoordinate s r) :=
        ∃ x ∈ B (ofLex a).2 (ofLex a).1.rev, ∃ y ∈ B (ofLex b).2 (ofLex b).1.rev, G.Adj x y
      change meets a b
      have hsym {a b} : meets a b → meets b a := fun ⟨x, hx, y, hy, hxy⟩ =>
        ⟨y, hy, x, hx, hxy.symm⟩
      have hcirc {a b : CylinderCoordinate s r} (hring : (ofLex a).1 = (ofLex b).1)
          (hrail : SectionRailBoundary.railCyclicNext (ofLex a).2 (ofLex b).2) : meets a b := by
        have hh : nextSpoke (ofLex a).2 = (ofLex b).2 := by
          rcases hrail with hlt | ⟨hlast, hzero⟩
          · apply Fin.ext
            exact (Nat.mod_eq_of_lt (hlt ▸ (ofLex b).2.isLt)).trans hlt
          · apply Fin.ext
            change ((ofLex a).2.val + 1) % r = (ofLex b).2.val
            rw [hlast, Nat.mod_self, hzero]
        obtain ⟨x, hx, y, hy, hxy⟩ := hCe (ofLex a).2 (ofLex a).1.rev
        exact ⟨x, Or.inl hx, y, Or.inl (hh ▸ hring ▸ hy), adj_of_labelled_link hH hxy⟩
      have hrad {a b : CylinderCoordinate s r} (hrail : (ofLex a).2 = (ofLex b).2)
          (hring : (ofLex b).1.val + 1 = (ofLex a).1.val) : meets a b := by
        let m : Fin (s - 1) := ⟨(ofLex a).1.rev.val, by
          change s - ((ofLex a).1.val + 1) < s - 1
          omega⟩
        have hj : right m = (ofLex b).1.rev := by
          apply Fin.ext
          change s - ((ofLex a).1.val + 1) + 1 = s - ((ofLex b).1.val + 1)
          have := (ofLex a).1.isLt
          omega
        have hi : left m = (ofLex a).1.rev := Fin.ext rfl
        exact ⟨u (ofLex a).2 m, Or.inl (hi ▸ hu _ _), z (ofLex a).2 m,
          hj ▸ hrail ▸ hTbag _ _ (T _ _).start_mem_support, adj_of_labelled_link hH (he _ _)⟩
      rcases h with ⟨hring, _, hf | hb⟩ | ⟨hrail, hf | hb⟩
      · exact hcirc hring hf
      · exact hsym (hcirc hring.symm hb)
      · exact hsym (hrad hrail.symm hf)
      · exact hrad hrail hb }
  refine ⟨R, ?_, ?_⟩
  · intro i
    let j : Fin s := ⟨s - 1, Nat.sub_lt hs zero_lt_one⟩
    change A.b (A.σ i) ∈ B i j
    apply Or.inl
    apply A.inter_sub_K_circ
    rw [← A.y_last]
    exact (A.mem_mid_V_ends _ j).2
  · intro k q hq
    rcases hq with h | ⟨m, _, h⟩
    · exact Or.inl (mem_iUnion.mpr ⟨_, hCK _ _ h⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨_, hWP (hTW _ m h)⟩)

/-- Lift a certificate on a capped three-ring cylinder using the rail
order and inner feet of the combed drawing. -/
theorem minor_of_cap_on_ordered_nest
    {V U : Type} {G : SimpleGraph V} {F : SimpleGraph U}
    {H : Graph V (Sym2 V)} (hH : H ≤ Graph.ofSimpleGraph G)
    {D : PlanarDrawing H} {r j : ℕ} {C : Fin 3 → Graph V (Sym2 V)}
    {P : Fin r → Graph V (Sym2 V)} {edges : List (Fin (r + j) × Fin (r + j))}
    (hC : IsNestedCircuitSeq D 3 C) (hP : Pairwise fun i j => Disjoint V(P i) V(P j))
    (A : OrderedNestedCylinderData D r 3 (by decide) C P) (B : MinorModel (capGraph edges) G)
    (hfoot : ∀ i : Fin r,
      B.bag (i.castAdd j) ∩ ((⋃ k, V(C k)) ∪ (⋃ k, V(P k))) = {A.b (A.σ i)})
    (hinside : ∀ i : Fin j, Disjoint (B.bag (i.natAdd r)) ((⋃ k, V(C k)) ∪ (⋃ k, V(P k))))
    (certificate : IsMinor F (cappedCylinder edges)) : IsMinor F G := by
  obtain ⟨R, hR, hs⟩ := rooted_ring_grid_of_ordered_nest hH hC hP A
  exact minor_of_cap_on_rooted_model R B (A.b ∘ A.σ) hR hs hfoot hinside certificate

end Paper2.ExtLinkages
