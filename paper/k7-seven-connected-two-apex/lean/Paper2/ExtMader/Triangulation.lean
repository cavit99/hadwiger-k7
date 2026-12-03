module

public import Paper2.ExtMader.Icosahedron
import GraphMinor.Crossing.PlanarEuler
import GraphMinor.GM11.ForestRegions
import GraphMinor.HP25.EdgeFaces
import GraphMinor.HP25.Rib
import GraphMinor.Surface.ChartCells

@[expose] public section

namespace Paper2.ExtMader

open SimpleGraph GraphMinor GraphMinor.Surface GraphMinor.HP25 GraphMinor.Crossing Set Topology

private theorem punctured_open_subset {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) :
    ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ O ∧ IsPreconnected (W \ {z}) := by
  let e := complexPlane.toHomeomorph
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (e.isOpenMap O hO) _ (mem_image_of_mem e hz)
  let W := e ⁻¹' Metric.ball (e z) r
  have hW : e '' (W \ {z}) = Metric.ball (e z) r \ {e z} := by
    ext x
    constructor
    · rintro ⟨w, ⟨hw, hwz⟩, rfl⟩
      exact ⟨hw, fun h => hwz (e.injective h)⟩
    · intro hx
      exact ⟨e.symm x, ⟨by simpa [W] using hx.1, fun h => hx.2
        ((e.apply_symm_apply x).symm.trans (congrArg e h))⟩, e.apply_symm_apply x⟩
  exact ⟨W, Metric.isOpen_ball.preimage e.continuous, Metric.mem_ball_self hr,
    fun q hq => by simpa using hb hq,
    e.isEmbedding.isInducing.isPreconnected_image.1 (hW.symm ▸ GM11.isPreconnected_ball_sdiff _ hr)⟩

variable {V : Type} [Finite V] {G : SimpleGraph V}

private theorem face_edges_at_most_three (d : PlaneEmbedding G univ) (hE : edgeCount G = 3 * order V - 6)
    (hV : 3 ≤ order V) (C : List V) (hC : IsCycleList G C) (f : Set ℂ) (hf : f ∈ d.faces) :
    (edgesOn (d.faceGraph f) univ).ncard ≤ 3 := by
  classical
  have hedges : edgesOn G univ = G.edgeSet := by
    ext z
    induction z using Sym2.ind with
    | h u v => simp [mem_edgesOn_iff]
  have hcount : (edgesOn G univ).ncard = 3 * order V - 6 := by simpa [hedges, edgeCount] using hE
  have hev := d.euler_ineq _ ⟨C.head (by have := hC.1; intro he; rw [he] at this; simp at this), trivial⟩ rfl
  have hnfaces := d.three_mul_faces_le_two_mul_edgesOn hC (fun _ _ => trivial)
  have hsat : 3 * d.faces.ncard = 2 * (edgesOn G univ).ncard := by
    rw [Set.ncard_univ] at hev
    change (edgesOn G univ).ncard + 2 ≤ order V + d.faces.ncard at hev
    omega
  let F := (d.faces_finite _ rfl).toFinset
  let E := (finite_edgesOn (G := G) d.finite).toFinset
  let w (f : Set ℂ) (e : Sym2 V) : ℕ := if d.IsFaceEdge f e then 1 else 0
  have hF (f : Set ℂ) : ∑ e ∈ E, w f e = (edgesOn (d.faceGraph f) univ).ncard := by
    rw [← Finset.card_filter, d.edgesOn_faceGraph_eq]
    have heq : ((finite_edgesOn (G := G) d.finite).subset (show {e ∈ edgesOn G univ | d.IsFaceEdge f e} ⊆
        edgesOn G univ from fun _ h => h.1)).toFinset = E.filter (d.IsFaceEdge f) := by
      ext e
      simp [E]
    rw [← heq, Set.ncard_eq_toFinset_card]
  have hcol (e : Sym2 V) (he : e ∈ E) : (∑ f ∈ F, w f e) ≤ 2 := by
    rw [← Finset.card_filter]
    have heq : ((d.faces_finite _ rfl).subset (show {f ∈ d.faces | d.IsFaceEdge f e} ⊆
        d.faces from fun _ h => h.1)).toFinset = F.filter (fun f => d.IsFaceEdge f e) := by
      ext f
      simp [F]
    have hfin : {f ∈ d.faces | d.IsFaceEdge f e}.Finite := (d.faces_finite _ rfl).subset fun _ h => h.1
    rw [← heq, ← Set.ncard_eq_toFinset_card _ hfin]
    exact d.ncard_faces_isFaceEdge_le_two (by simpa [E] using he)
  have hrow (f : Set ℂ) (hf : f ∈ F) : 3 ≤ ∑ e ∈ E, w f e := by
    obtain ⟨K, hK, hKR⟩ := d.exists_cycle_faceGraph hC (fun _ _ => trivial) (by simpa [F] using hf)
    rw [hF]
    exact hK.1.trans (isCycleList_length_le_edgesOn d.finite hK hKR)
  have hsum : (∑ a ∈ F, ∑ e ∈ E, w a e) ≤ ∑ _ ∈ E, 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum hcol
  by_contra! h
  have hlt : (∑ _ ∈ F, 3) < (∑ a ∈ F, ∑ e ∈ E, w a e) := by
    apply Finset.sum_lt_sum hrow
    exact ⟨f, by simpa [F] using hf, by rwa [hF]⟩
  have h : 3 * d.faces.ncard < 2 * (edgesOn G univ).ncard := by
    have hFcard : F.card = d.faces.ncard := (Set.ncard_eq_toFinset_card _ (d.faces_finite _ rfl)).symm
    have hEcard : E.card = (edgesOn G univ).ncard := (Set.ncard_eq_toFinset_card _
      (finite_edgesOn (G := G) d.finite)).symm
    simpa [Finset.sum_const, hFcard, hEcard, Nat.mul_comm] using hlt.trans_le hsum
  exact h.not_ge hsat.ge

private theorem frontier_of_triangle_edges (d : PlaneEmbedding G univ)
    (hdeg : ∀ v, ∃ w, G.Adj v w) {f : Set ℂ} (hf : f ∈ d.faces) {a b c : V}
    (ht : IsTriangleOn (d.faceGraph f) univ a b c)
    (hcount : (edgesOn (d.faceGraph f) univ).ncard ≤ 3) :
    frontier f = d.cycleImage [a, b, c] := by
  classical
  have hab := ht.2.2.2.1
  have hbc := ht.2.2.2.2.1
  have hac := ht.2.2.2.2.2
  let T : Set (Sym2 V) := {s(a, b), s(b, c), s(c, a)}
  have hTsub : T ⊆ edgesOn (d.faceGraph f) univ := by
    intro e he
    rcases he with rfl | rfl | rfl
    · exact mem_edgesOn_iff.2 ⟨trivial, trivial, hab⟩
    · exact mem_edgesOn_iff.2 ⟨trivial, trivial, hbc⟩
    · exact mem_edgesOn_iff.2 ⟨trivial, trivial, hac.symm⟩
  have hTab : s(a, b) ≠ s(b, c) := by simp [hab.ne, hac.ne]
  have hTac : s(a, b) ≠ s(c, a) := by simp [hac.ne, hbc.ne]
  have hTbc : s(b, c) ≠ s(c, a) := by simp [hbc.ne, hab.ne.symm]
  have hTcard : T.ncard = 3 := by
    simp [T, Set.ncard_insert_of_notMem, hTab, hTac, hTbc]
  have hTeq := Set.eq_of_subset_of_ncard_le hTsub (hTcard.symm ▸ hcount)
  have hcycle : d.cycleImage [a, b, c] = d.line a b ∪ d.line b c ∪ d.line c a := by
    simp [PlaneEmbedding.cycleImage, List.rotate, union_assoc]
  have hCsubset : d.cycleImage [a, b, c] ⊆ frontier f := by
    rw [hcycle]
    exact union_subset (union_subset hab.2.2.2 hbc.2.2.2) hac.symm.2.2.2
  have hCclosed : IsClosed (d.cycleImage [a, b, c]) := by
    rw [hcycle]
    exact (((d.isLine a trivial b trivial hab.2.2.1).isCompact.isClosed).union
      (d.isLine b trivial c trivial hbc.2.2.1).isCompact.isClosed).union
      (d.isLine c trivial a trivial hac.2.2.1.symm).isCompact.isClosed
  have hfrU : frontier f ⊆ d.U := by
    obtain ⟨z, _, rfl⟩ := hf
    rw [← compl_eq_univ_sdiff]
    exact frontier_component_subset d.isClosed_U z
  have hfU := (d.isOpen_of_mem_faces hf).2.2
  have hfr : frontier f ⊆ d.cycleImage [a, b, c] ∪ d.pt '' univ := by
    intro p hp
    by_cases hpV : p ∈ d.pt '' univ
    · exact Or.inr hpV
    · apply Or.inl
      have hpL := (hfrU hp).resolve_left hpV
      simp only [mem_iUnion] at hpL
      obtain ⟨u, _, v, _, huv, hpL⟩ := hpL
      obtain ⟨f₁, _, f₂, _, hf₁, hf₂, hboth, _⟩ := d.edge_faces (mem_univ u) (mem_univ v) huv
      have hd (x : V) : p ≠ d.pt x := fun he => hpV ⟨x, trivial, he.symm⟩
      have hfL : d.line u v ⊆ frontier f := by
        rcases hboth f hf p hpL (hd u) (hd v) hp.1 with rfl | rfl <;> assumption
      have he : s(u, v) ∈ T := hTeq.symm ▸ (mem_edgesOn_iff.2 ⟨trivial, trivial,
        trivial, trivial, huv, hfL⟩ : s(u, v) ∈ edgesOn (d.faceGraph f) univ)
      have hc : PlaneEmbedding.IsCycleEdge [a, b, c] u v := by
        rcases he with h₁ | h₂ | h₃
        · exact ⟨(a,b), by simp [List.rotate], h₁⟩
        · exact ⟨(b,c), by simp [List.rotate], h₂⟩
        · exact ⟨(c,a), by simp [List.rotate], h₃⟩
      have htc : IsTriangleOn G univ a b c :=
        ⟨trivial, trivial, trivial, hab.2.2.1, hbc.2.2.1, hac.2.2.1⟩
      exact (d.line_subset_cycleImage_iff htc.isCycleList (fun _ _ => trivial) trivial trivial huv).2 hc hpL
  refine Subset.antisymm ?_ hCsubset
  intro z hz
  by_contra hn
  obtain ⟨v, _, rfl⟩ := (hfr hz).resolve_left hn
  let O := (d.cycleImage [a, b, c] ∪ (d.pt '' univ) \ {d.pt v})ᶜ
  have hO : IsOpen O := (hCclosed.union
    ((finite_univ.image d.pt).sdiff (t := {d.pt v})).isClosed).isOpen_compl
  have hvO : d.pt v ∈ O := by simp [O, hn]
  obtain ⟨W, hW, hvW, hsub, hpre⟩ := punctured_open_subset hO hvO
  obtain ⟨x, hx, hxf⟩ := mem_closure_iff.mp hz.1 W hW hvW
  have hvf : d.pt v ∉ f := fun h => hfU h (d.pt_mem_U trivial)
  obtain ⟨w, hvw⟩ := hdeg v
  have hl := d.isLine v trivial w trivial hvw
  obtain ⟨y, hy, hyL⟩ := mem_closure_iff.mp (hl.subset_closure_diff hl.left_mem) W hW hvW
  obtain ⟨p, hp, hpf⟩ := inter_frontier_nonempty_of_isPreconnected hpre
    ⟨x, ⟨hx, fun he => hvf (he ▸ hxf)⟩, hxf⟩
    ⟨y, ⟨hy, fun he => hyL.2 (Or.inl he)⟩,
      fun hyf => hfU hyf (d.line_subset_U trivial trivial hvw hyL.1)⟩
  exact hsub hp.1 ((hfr hpf).elim Or.inl (fun h => Or.inr ⟨h, hp.2⟩))

/-- A plane graph with an existing cycle, no isolated vertices and the sharp
Euler edge count has triangular faces in its given embedding. -/
theorem isTriangulation_of_edgeCount (h : IsPlanar G) (hE : edgeCount G = 3 * order V - 6)
    (hV : 3 ≤ order V) (hdeg : ∀ v, ∃ w, G.Adj v w) {C : List V} (hC : IsCycleList G C) :
    IsTriangulation G := by
  obtain ⟨d⟩ := h
  refine ⟨d, ?_⟩
  intro f hf
  have hcount := face_edges_at_most_three d hE hV C hC f hf
  obtain ⟨K, hK, hKR⟩ := d.exists_cycle_faceGraph hC (fun _ _ => trivial) hf
  have hlen := (isCycleList_length_le_edgesOn d.finite hK hKR).trans hcount
  have h3 := hK.1
  have he : K.length = 3 := by omega
  rcases K with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> try simp at he
  have hab := hK.2.2 (a, b) (by simp [List.rotate])
  have hbc := hK.2.2 (b, c) (by simp [List.rotate])
  have hca := hK.2.2 (c, a) (by simp [List.rotate])
  exact ⟨a, b, c, ⟨trivial, trivial, trivial, hab.2.2.1, hbc.2.2.1, hca.2.2.1.symm⟩,
    frontier_of_triangle_edges d hdeg hf ⟨trivial, trivial, trivial, hab, hbc, hca.symm⟩ hcount⟩

end Paper2.ExtMader

namespace Paper2

theorem icosahedron_triangulation : IsTriangulation icosahedron :=
  ExtMader.isTriangulation_of_edgeCount icosahedron_planar
    (by simp [icosahedron_edgeCount]) (by simp) (by decide)
    ((show GraphMinor.HP25.IsTriangleOn icosahedron Set.univ (0 : Fin 12) 1 2 from
      ⟨trivial, trivial, trivial, by decide, by decide, by decide⟩).isCycleList)

end Paper2
