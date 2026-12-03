module

public import Paper2.ExtBridges.DiscPeeling
public import Paper2.ExtBridges.PlanarTriangulation
import GraphMinor.HP25.Embedding
import GraphMinor.Surface.SurfaceGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

public section

namespace Paper2.ExtBridges

open GraphMinor.HP25 GraphMinor.Crossing GraphMinor.Surface Set SimpleGraph
open scoped BigOperators

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The total truncated degree deficiency away from a specified boundary. -/
@[expose] noncomputable def interiorDefect [Finite V] (G : SimpleGraph V) (B : Set V) : ℕ :=
  ∑ v ∈ (Set.toFinite Bᶜ).toFinset, (6 - degree G v)

private theorem pullback_degree (i : H ↪g G) {x : W}
    (h : G.neighborSet (i x) ⊆ range i) : degree H x = degree G (i x) := by
  unfold degree
  rw [← ncard_image_of_injective _ i.injective]
  congr 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact i.map_adj_iff.mpr hy
  · intro y hy
    obtain ⟨w, rfl⟩ := h hy
    exact ⟨w, i.map_adj_iff.mp hy, rfl⟩

private theorem sum_degree [Fintype V] (G : SimpleGraph V) :
    ∑ v, degree G v = 2 * edgeCount G := by
  classical
  have hE : edgeCount G = G.edgeFinset.card := by
    simp only [edgeCount, SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [hE]
  simpa only [degree, ncard_neighborSet] using
    G.sum_degrees_eq_twice_card_edges

private theorem induced_edgeCount (G : SimpleGraph V) (B : Set V) :
    edgeCount (G.induce B) = (edgesOn G B).ncard := by
  let j : (G.induce B).edgeSet → edgesOn G B := fun x =>
    ⟨x.val.map Subtype.val, by
      obtain ⟨x, hx⟩ := x
      induction x using Sym2.ind with
      | _ u v => exact mem_edgesOn_iff.mpr ⟨u.property, v.property, hx⟩⟩
  have hi : Function.Injective j := fun _ _ h =>
    Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  have hs : Function.Surjective j := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv, e⟩ := mem_edgesOn_iff.mp he
      exact ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), e⟩, rfl⟩
  exact (Nat.card_coe_set_eq _).symm.trans
    ((Nat.card_congr (Equiv.ofBijective j ⟨hi, hs⟩)).trans (Nat.card_coe_set_eq _))

private theorem sum_degree_on_compl [Fintype V] (G : SimpleGraph V) (B : Set V) :
    ∃ t : ℕ, edgeCount G = edgeCount (G.induce Bᶜ) + edgeCount (G.induce B) + t ∧
      6 * Bᶜ.ncard ≤ 2 * edgeCount (G.induce Bᶜ) + t + interiorDefect G B := by
  classical
  let χ (u v : V) : ℕ := if G.Adj u v then 1 else 0
  have hχ (u v : V) : χ u v = χ v u := by simp [χ, adj_comm]
  have degree_as_sum {T : Type} [Fintype T] (K : SimpleGraph T) (v : T) :
      degree K v = ∑ w, if K.Adj v w then 1 else 0 := by
    rw [degree, ncard_eq_toFinset_card', ← Finset.card_filter]
    congr 1
    ext w
    simp
  have split (f : V → ℕ) : (∑ u : B, f u.val) + (∑ u : (Bᶜ : Set V), f u.val) = ∑ u, f u := by
    calc
      _ = ∑ u : B ⊕ (Bᶜ : Set V), f (Equiv.Set.sumCompl B u) := by
        rw [Fintype.sum_sum_type]
        rfl
      _ = _ := Fintype.sum_equiv (Equiv.Set.sumCompl B) _ _ (fun _ => rfl)
  let t := ∑ u : B, ∑ v : (Bᶜ : Set V), χ u.val v.val
  have hsplit (v : V) : degree G v = (∑ u : B, χ v u.val) + ∑ u : (Bᶜ : Set V), χ v u.val :=
    (degree_as_sum G v).trans (split (χ v)).symm
  have hIn : (∑ v : (Bᶜ : Set V), degree G v.val) = 2 * edgeCount (G.induce Bᶜ) + t := by
    simp only [hsplit, Finset.sum_add_distrib]
    have hX : (∑ v : (Bᶜ : Set V), ∑ u : B, χ v.val u.val) = t := by
      calc
        _ = ∑ v : (Bᶜ : Set V), ∑ u : B, χ u.val v.val :=
          Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => hχ v.val u.val))
        _ = _ := Finset.sum_comm
    rw [hX, add_comm]
    congr 1
    calc
      _ = ∑ v : (Bᶜ : Set V), degree (G.induce Bᶜ) v := by
        simp only [degree_as_sum, χ, induce_adj]
      _ = _ := sum_degree _
  have hOut : (∑ v : B, degree G v.val) = 2 * edgeCount (G.induce B) + t := by
    simp only [hsplit, Finset.sum_add_distrib]
    congr 1
    calc
      _ = ∑ v : B, degree (G.induce B) v := by
        simp only [degree_as_sum, χ, induce_adj]
      _ = _ := sum_degree _
  have he := split (degree G)
  rw [hIn, hOut, sum_degree] at he
  refine ⟨t, by omega, ?_⟩
  have hDef : interiorDefect G B = ∑ v : (Bᶜ : Set V), (6 - degree G v.val) := by
    unfold interiorDefect
    exact Finset.sum_subtype _ (fun v => (Set.toFinite Bᶜ).mem_toFinset) _
  rw [← hIn, hDef, ← Finset.sum_add_distrib]
  calc
    6 * Bᶜ.ncard = ∑ _ : (Bᶜ : Set V), (6 : ℕ) := by
      rw [← Set.fintypeCard_eq_ncard (Bᶜ : Set V), Finset.sum_const, Finset.card_univ]
      simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun _ _ => by omega)

private theorem component_counts [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (C : Fin m ≃ G.ConnectedComponent) :
    order V = (∑ i, order (C i).supp) ∧ edgeCount G = ∑ i, edgeCount (C i).toSimpleGraph := by
  classical
  let j : (Σ i : Fin m, (C i).supp) ≃ V := Equiv.ofBijective (fun x => x.2.val) (by
    constructor
    · rintro ⟨i, ⟨u, hu⟩⟩ ⟨k, ⟨v, hv⟩⟩ h
      change u = v at h
      subst v
      have he := C.injective (ConnectedComponent.eq_of_common_vertex hu hv)
      subst k
      rfl
    · intro v
      let i := C.symm (G.connectedComponentMk v)
      have h : v ∈ (C i).supp := by
        rw [C.apply_symm_apply, ConnectedComponent.mem_supp_iff]
      exact ⟨⟨i, ⟨v, h⟩⟩, rfl⟩)
  have hOrd := Nat.card_congr j
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma] at hOrd
  refine ⟨by simpa only [order, Nat.card_eq_fintype_card] using hOrd.symm, ?_⟩
  have hDeg (i : Fin m) (v : (C i).supp) :
      degree (C i).toSimpleGraph v = degree G v.val := by
    apply pullback_degree (SimpleGraph.Embedding.induce (C i).supp)
    intro w e
    exact ⟨⟨w, (C i).mem_supp_of_adj_mem_supp v.property e⟩, rfl⟩
  have hh : 2 * edgeCount G = 2 * ∑ i, edgeCount (C i).toSimpleGraph := by
    calc
      _ = ∑ v : V, degree G v := (sum_degree G).symm
      _ = ∑ x : (Σ i : Fin m, (C i).supp), degree G x.2.val :=
        (Fintype.sum_equiv j _ _ (fun _ => rfl)).symm
      _ = ∑ i, ∑ v : (C i).supp, degree (C i).toSimpleGraph v := by
        rw [Fintype.sum_sigma]
        simp only [hDeg]
      _ = _ := by rw [Finset.mul_sum]; simp only [sum_degree]
  omega

private def pullbackEmbedding [Finite W] (φ : PlaneEmbedding G univ) (i : H ↪g G) :
    PlaneEmbedding H univ where
  pt := φ.pt ∘ i
  line := fun u v => φ.line (i u) (i v)
  finite := toFinite _
  injOn := fun _ _ _ _ h => i.injective (φ.injOn (mem_univ _) (mem_univ _) h)
  line_comm := fun u v => φ.line_comm (i u) (i v)
  isLine := fun u _ v _ h => φ.isLine (i u) (mem_univ _) (i v) (mem_univ _) (i.map_adj_iff.mpr h)
  inter := by
    intro u _ v _ a _ b _ e e' hne z hz
    have hne' : s(i u, i v) ≠ s(i a, i b) := fun h => hne (Sym2.map.injective i.injective h)
    obtain ⟨w, ⟨hw, hw'⟩, he⟩ := φ.inter (i u) (mem_univ _) (i v) (mem_univ _)
      (i a) (mem_univ _) (i b) (mem_univ _) (i.map_adj_iff.mpr e) (i.map_adj_iff.mpr e') hne' hz
    rcases hw with rfl | rfl
    · exact ⟨u, ⟨by simp, hw'.imp (fun h => i.injective h) (fun h => i.injective h)⟩, he⟩
    · exact ⟨v, ⟨by simp, hw'.imp (fun h => i.injective h) (fun h => i.injective h)⟩, he⟩
  avoid := by
    intro u _ v _ e w _ h
    exact (φ.avoid (i u) (mem_univ _) (i v) (mem_univ _) (i.map_adj_iff.mpr e)
      (i w) (mem_univ _) h).imp (fun he => i.injective he) (fun he => i.injective he)

private theorem pullbackEmbedding_faces [Finite W] (φ : PlaneEmbedding G univ) (i : H ↪g G) :
    (pullbackEmbedding φ i).faces = (φ.restrict (subset_univ (range i))).faces := by
  let ψ := φ.restrict (subset_univ (range i))
  let E := pullbackEmbedding φ i
  have hU : E.U = ψ.U := by
    refine Subset.antisymm ?_ ?_
    · rintro z (⟨w, _, rfl⟩ | hz)
      · exact ψ.pt_mem_U (mem_range_self w)
      · simp only [mem_iUnion] at hz
        obtain ⟨u, _, v, _, e, hz'⟩ := hz
        exact ψ.line_subset_U (mem_range_self u) (mem_range_self v) (i.map_adj_iff.mpr e) hz'
    · rintro z (⟨_, ⟨w, rfl⟩, rfl⟩ | hz)
      · exact E.pt_mem_U (mem_univ w)
      · simp only [mem_iUnion] at hz
        obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, e, hz'⟩ := hz
        exact E.line_subset_U (mem_univ u) (mem_univ v) (i.map_adj_iff.mp e) hz'
  change componentsIn (univ \ E.U) = componentsIn (univ \ ψ.U)
  rw [hU]

private theorem defect_pullback [Finite V] [Finite W] (i : H ↪g G) {A : Set W} {B : Set V}
    (h : ∀ x ∉ A, i x ∉ B ∧ degree H x = degree G (i x)) :
    interiorDefect H A ≤ interiorDefect G B := by
  classical
  let j : W ↪ V := ⟨i, i.injective⟩
  let X := (Set.toFinite Aᶜ).toFinset
  let Y := (Set.toFinite Bᶜ).toFinset
  have hsub : X.map j ⊆ Y := by
    rintro _ hx
    obtain ⟨x, hx', rfl⟩ := Finset.mem_map.mp hx
    exact (Set.toFinite Bᶜ).mem_toFinset.mpr (h x ((Set.toFinite Aᶜ).mem_toFinset.mp hx')).1
  change (∑ x ∈ X, (6 - degree H x)) ≤ ∑ y ∈ Y, (6 - degree G y)
  calc
    _ = ∑ x ∈ X, (6 - degree G (i x)) := Finset.sum_congr rfl (fun x hx => by
      rw [(h x ((Set.toFinite Aᶜ).mem_toFinset.mp hx)).2])
    _ = ∑ y ∈ X.map j, (6 - degree G y) := (Finset.sum_map X j (fun y => 6 - degree G y)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

private theorem planar_degreeSum_add_six_le [Finite V] [Nonempty V]
    (G : SimpleGraph V) (hP : IsPlanar G) : 2 * edgeCount G + 6 ≤ 6 * order V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hn : 3 ≤ order V
  · have he := (euler G hn hP).1
    omega
  · have hpos : 0 < order V := Nat.card_pos
    have hb (v : V) : degree G v < order V := by
      simpa only [degree, ncard_neighborSet, order, Nat.card_eq_fintype_card] using
        G.degree_lt_card_verts v
    have hdeg : (∑ v, degree G v) ≤ order V * (order V - 1) := by
      calc
        _ ≤ ∑ _ : V, (order V - 1) := Finset.sum_le_sum (fun v _ => by have := hb v; omega)
        _ = _ := by simp [Nat.card_eq_fintype_card]
    rw [sum_degree] at hdeg
    have hn' : order V = 1 ∨ order V = 2 := by omega
    rcases hn' with h | h <;> rw [h] at hdeg ⊢ <;> omega

/-- A nonempty planar graph has total degree deficiency at least six. -/
theorem six_le_totalDefect [Finite V] [Nonempty V] (G : SimpleGraph V) (hP : IsPlanar G) :
    6 ≤ interiorDefect G ∅ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hDef : interiorDefect G ∅ = ∑ v, (6 - degree G v) := by
    unfold interiorDefect
    congr 1
    ext v
    simp
  have hsum : 6 * order V ≤ (∑ v, degree G v) + interiorDefect G ∅ := by
    rw [hDef, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : V, (6 : ℕ) := by simp [order, Nat.card_eq_fintype_card, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => by omega)
  rw [sum_degree] at hsum
  have hE := planar_degreeSum_add_six_le G hP
  omega

/-- In a planar graph, a boundary of at most two vertices cannot enclose
any vertex if every vertex off the boundary has degree at least six. -/
theorem order_le_small_boundary_of_minDegree_six [Finite V] (G : SimpleGraph V)
    (E : PlaneEmbedding G univ) (B : Set V) (hB : B.ncard ≤ 2)
    (hDegree : ∀ v ∉ B, 6 ≤ degree G v) : order V ≤ B.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hSize : B.ncard + Bᶜ.ncard = order V := ncard_add_ncard_compl _
  by_contra! hn
  have hI : (Bᶜ : Set V).Nonempty := (ncard_pos (toFinite _)).mp (by omega)
  let _ : Nonempty ↥(Bᶜ : Set V) := nonempty_coe_sort.mpr hI
  have h3 : 3 ≤ order V := by
    obtain ⟨v, hv⟩ := hI
    have hDeg : 6 ≤ G.degree v := by
      simpa only [degree, ncard_neighborSet] using hDegree v hv
    have hLt : G.degree v < order V := by
      simpa only [order, Nat.card_eq_fintype_card] using G.degree_lt_card_verts v
    omega
  have hDef : interiorDefect G B = 0 := Finset.sum_eq_zero (fun v hv =>
    Nat.sub_eq_zero_of_le (hDegree v ((Set.toFinite Bᶜ).mem_toFinset.mp hv)))
  obtain ⟨t, hEdges, hDegreeSum⟩ := sum_degree_on_compl G B
  rw [hDef, add_zero] at hDegreeSum
  have hEuler := (euler G h3 ⟨E⟩).1
  have ht : t = 0 := by omega
  have hInner := planar_degreeSum_add_six_le (G.induce Bᶜ)
    ⟨pullbackEmbedding E (SimpleGraph.Embedding.induce Bᶜ)⟩
  change 2 * edgeCount (G.induce Bᶜ) + 6 ≤ 6 * Nat.card ↥(Bᶜ : Set V) at hInner
  rw [Nat.card_coe_set_eq] at hInner
  omega

/-- If the specified boundary induces a connected graph and the interior
deficiency is at most five, every component meets that boundary. -/
theorem connected_of_low_defect_and_boundary_connected [Finite V] (G : SimpleGraph V)
    (E : PlaneEmbedding G univ) (B : Set V) (hB : (G.induce B).Connected)
    (hd : interiorDefect G B ≤ 5) : G.Connected := by
  have meets (C : G.ConnectedComponent) : ∃ v ∈ C.supp, v ∈ B := by
    by_contra! h
    let i : C.toSimpleGraph ↪g G := SimpleGraph.Embedding.induce C.supp
    let _ := C.connected_toSimpleGraph.nonempty
    have hDef : interiorDefect C.toSimpleGraph ∅ ≤ interiorDefect G B := by
      apply defect_pullback i
      intro v _
      refine ⟨h _ v.property, pullback_degree i ?_⟩
      intro w e
      exact ⟨⟨w, C.mem_supp_of_adj_mem_supp v.property e⟩, rfl⟩
    have := six_le_totalDefect C.toSimpleGraph ⟨pullbackEmbedding E i⟩
    omega
  obtain ⟨r⟩ := hB.nonempty
  let _ : Nonempty V := ⟨r.val⟩
  refine { preconnected := ?_ }
  intro u v
  obtain ⟨a, ha, haB⟩ := meets (G.connectedComponentMk u)
  obtain ⟨b, hb, hbB⟩ := meets (G.connectedComponentMk v)
  have hUa : G.Reachable u a := (G.connectedComponentMk u).reachable_of_mem_supp
    ((ConnectedComponent.mem_supp_iff _ _).mpr rfl) ha
  have hVb : G.Reachable v b := (G.connectedComponentMk v).reachable_of_mem_supp
    ((ConnectedComponent.mem_supp_iff _ _).mpr rfl) hb
  exact hUa.trans (((hB.preconnected ⟨a, haB⟩ ⟨b, hbB⟩).map
    (SimpleGraph.Embedding.induce B).toHom).trans hVb.symm)

/-- A cycle connects the graph induced on its vertices. -/
theorem cycle_vertices_connected {C : List V} (hC : IsCycleList G C) :
    (G.induce {v | v ∈ C}).Connected := by
  have hn : C ≠ [] := by
    rintro rfl
    simp [IsCycleList] at hC
  let hP := hC.isPathList (R := univ) (fun _ _ => mem_univ _)
  let p := Walk.ofSupport C hn hP.2.1
  have hs : p.support = C := Walk.support_ofSupport hn hP.2.1
  rw [← hs]
  exact p.connected_induce_support

/-- Delete the outer boundary, then recurse on each component of the
remaining drawing. In a cyclic graph the perimeter is the number of
distinct edges on its unbounded face. -/
theorem boundaryPeeling_of_connected [Finite V] (G : SimpleGraph V)
    (φ : PlaneEmbedding G univ) (hG : G.Connected) {f : Set ℂ} (hf : f ∈ φ.faces)
    (hfUnbounded : ¬ Bornology.IsBounded f) {loss d : ℕ} (hloss : loss + d ≤ 6)
    (hd : interiorDefect G {v | φ.pt v ∈ frontier f} ≤ d) :
    ∃ p, BoundaryPeeling loss (order V) p ∧ edgeCount G + p + 3 ≤ 3 * order V ∧
      ((∃ C, IsCycleList G C) → p = edgeCount (φ.faceGraph f)) := by
  classical
  suffices h : ∀ n : ℕ, ∀ {W : Type} [Finite W] (H : SimpleGraph W) (E : PlaneEmbedding H univ)
      (hH : H.Connected) (g : Set ℂ), order W = n → g ∈ E.faces → ¬ Bornology.IsBounded g →
      interiorDefect H {v | E.pt v ∈ frontier g} ≤ d →
      ∃ p, BoundaryPeeling loss (order W) p ∧ edgeCount H + p + 3 ≤ 3 * order W ∧
        ((∃ C, IsCycleList H C) → p = edgeCount (E.faceGraph g)) by
    exact h _ G φ hG f rfl hf hfUnbounded hd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ H E hH g hn hg hgUnbounded hdH
    let _ : Fintype W := Fintype.ofFinite W
    let B : Set W := {v | E.pt v ∈ frontier g}
    change interiorDefect H B ≤ d at hdH
    by_cases hcyc : ∃ L, IsCycleList H L
    · obtain ⟨L, hL⟩ := hcyc
      let p := edgeCount (E.faceGraph g)
      have hpB : B.ncard ≤ p := faceVertexCount_le_faceEdgeCount E hH hL hg
      have hpA : p ≤ edgeCount (H.induce B) := by
        rw [induced_edgeCount]
        exact faceEdgeCount_le_edgesOn E g
      have hEuler := edgeCount_add_faceEdgeCount_le E hH hL hg
      have horder : B.ncard + Bᶜ.ncard = order W := ncard_add_ncard_compl _
      by_cases hI : (Bᶜ : Set W).Nonempty
      · let K := H.induce Bᶜ
        let _ : Fintype K.ConnectedComponent := Fintype.ofFinite _
        have hCpos : 0 < Fintype.card K.ConnectedComponent := by
          obtain ⟨w, hw⟩ := hI
          exact Fintype.card_pos_iff.mpr ⟨K.connectedComponentMk ⟨w, hw⟩⟩
        let c := Fintype.card K.ConnectedComponent - 1
        have hc : c + 1 = Fintype.card K.ConnectedComponent := by dsimp [c]; omega
        let C := (finCongr hc).trans (Fintype.equivFin K.ConnectedComponent).symm
        let I (j : Fin (c + 1)) : (C j).toSimpleGraph ↪g H := {
          toFun := fun v => v.val.val
          inj' := fun _ _ h => Subtype.ext (Subtype.ext h)
          map_rel_iff' := Iff.rfl }
        let E' (j : Fin (c + 1)) := pullbackEmbedding E (I j)
        choose g' hg' hg'Unbounded using fun j : Fin (c + 1) => (E' j).exists_unbounded_face
        have hB : B.Nonempty := by
          obtain ⟨D, hD, _⟩ := E.exists_cycle_faceGraph hL (fun _ _ => mem_univ _) hg
          rcases D with _ | ⟨u, _ | ⟨v, t⟩⟩
          · simp [IsCycleList] at hD
          · simp [IsCycleList] at hD
          have huv : (u, v) ∈ (u :: v :: t).zip ((u :: v :: t).rotate 1) := by
            rw [zip_rotate_one_cons]
            exact List.mem_cons_self
          have e := hD.2.2 _ huv
          exact ⟨u, e.2.2.2 (E.isLine u (mem_univ _) v (mem_univ _) e.2.2.1).left_mem⟩
        have hBpos : 0 < B.ncard := (ncard_pos (toFinite B)).mpr hB
        have hchild (j : Fin (c + 1)) : order (C j).supp < n := by
          have hle := Nat.card_le_card_of_injective
            (fun v : (C j).supp => v.val) Subtype.val_injective
          rw [Nat.card_coe_set_eq (Bᶜ : Set W)] at hle
          exact lt_of_le_of_lt hle (by omega)
        have hDef (j : Fin (c + 1)) :
            interiorDefect (C j).toSimpleGraph {v | (E' j).pt v ∈ frontier (g' j)} ≤ d := by
          refine (defect_pullback (I j) (B := B) ?_).trans hdH
          intro v hv
          refine ⟨v.val.property, pullback_degree (I j) ?_⟩
          intro w e
          by_cases hw : w ∈ B
          · have hw' : w ∉ range (I j) := by
              rintro ⟨u, rfl⟩
              exact u.val.property hw
            have hgf : g' j ∈ (E.restrict (subset_univ (range (I j)))).faces := by
              rw [← pullbackEmbedding_faces]
              exact hg' j
            exact (hv (frontier_of_adj_to_deleted_outerVertex E hg hgf hgUnbounded
              (hg'Unbounded j) (mem_range_self v) hw' e hw)).elim
          · let z : (Bᶜ : Set W) := ⟨w, hw⟩
            exact ⟨⟨z, (C j).mem_supp_of_adj_mem_supp v.property e⟩, rfl⟩
        choose p' cert hEuler' _ using fun j : Fin (c + 1) =>
          ih _ (hchild j) (C j).toSimpleGraph (E' j) (C j).connected_toSimpleGraph
            (g' j) rfl (hg' j) (hg'Unbounded j) (hDef j)
        obtain ⟨hOrd, hEdge⟩ := component_counts K C
        change Nat.card ↥(Bᶜ : Set W) = ∑ j, order ↥(C j) at hOrd
        rw [Nat.card_coe_set_eq] at hOrd
        have hInEuler : edgeCount K + (∑ j, p' j) + 3 * (c + 1) ≤ 3 * Bᶜ.ncard := by
          have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hEuler' j)
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin] at hs
          rw [hOrd, hEdge]
          simpa only [Nat.nsmul_eq_mul, Nat.mul_comm] using hs
        obtain ⟨t, ht, hdeg⟩ := sum_degree_on_compl H B
        have hh : (∑ j, p' j) + 6 + 3 * c ≤ p + d := by
          apply perimeter_after_peeling (e := edgeCount K) (a := edgeCount (H.induce B))
            (t := t) (n := Bᶜ.ncard) (b := B.ncard) ?_ hInEuler ?_ (by omega)
          · rwa [← ht, horder]
          · exact hdeg.trans (Nat.add_le_add_left hdH _)
        exact ⟨p, .peel (fun j => order ↥(C j)) p' cert (by omega) (by omega), hEuler, fun _ => rfl⟩
      · have hEmpty : (Bᶜ : Set W) = ∅ := not_nonempty_iff_eq_empty.mp hI
        simp only [hEmpty, ncard_empty, add_zero] at horder
        exact ⟨p, .boundary (horder ▸ hpB), hEuler, fun _ => rfl⟩
    · have hAcyc := E.faces_ncard_of_acyclic (fun ⟨L, hL, _⟩ => hcyc ⟨L, hL⟩)
      have hEuler := connected_euler H E hH
      have hE : edgesOn H univ = H.edgeSet := by ext u; simp [edgesOn]
      have hSize : edgeCount H + 2 = order W + 1 := by simpa [hE, hAcyc.2.2, edgeCount] using hEuler
      have hPos : 0 < order W := Nat.card_pos_iff.mpr ⟨hH.nonempty, inferInstance⟩
      by_cases h1 : order W = 1
      · exact ⟨0, by rw [h1]; exact .singleton, by omega, fun h => (hcyc h).elim⟩
      · exact ⟨order W, .boundary le_rfl, by omega, fun h => (hcyc h).elim⟩

end Paper2.ExtBridges
