module

public import Paper2.ExtDT2014.InternalCellLinks
public import Paper2.ExtDT2014.MinorEdgeOrientation
import GraphMinor.GM17.CellPartitionChord
import GraphMinor.GM17.Section9

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Hypergraph GraphMinor.Surface

variable {V E Z : Type} {G : Hypergraph V E} [TopologicalSpace Z]

/-- A representative edge of a graph has precisely the two witnessed ends
in the two disjoint branch bags. -/
private theorem ends_eq_of_branch_contact (hG : G.IsGraph) {f : E} {A B : Set V}
    (hAB : Disjoint A B) {x y : V} (hx : x ∈ A) (hy : y ∈ B)
    (hfx : G.Inc f x) (hfy : G.Inc f y) : G.ends f = {x, y} := by
  have hne : x ≠ y := fun h => disjoint_left.mp hAB hx (h.symm ▸ hy)
  exact (eq_of_subset_of_ncard_le (pair_subset hfx hfy)
    (by rw [ncard_pair hne]; exact (hG f (G.edge_mem_of_inc hfx)).2)
    (G.vertexSet_finite.subset (fun _ h => G.vertex_mem_of_inc h))).symm

/-- Keep the separate contact edges of each internal cell when realising
the capped drawing as a minor. Parallel drawn edges from different cells
then have distinct representatives in the host. -/
theorem exists_injective_cell_edge_representatives
    (π : Portrayal G) (hG : G.IsGraph) {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : IsTangle G θ T) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (hdom : π.domγ = π.Γ.N) (hnode : ∀ n ∈ π.Γ.N, ∃ c ∈ π.Γ.C, n ∈ tilde c)
    (cap : GM19.IsCappedSurface π.S Z) {D : Drawing Z} (hDV : D.V = cap.emb '' π.Γ.N)
    (hedge : ∀ e ∈ D.E, ∃ c L u v, π.Γ.IsGap c L u v ∧ ¬ (c ∩ bd π.S).Nonempty ∧
      e = cap.emb '' (L \ π.Γ.N))
    (hgap : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → ∀ u ∈ tilde c, ∀ v ∈ tilde c, u ≠ v →
      ∃! L, π.Γ.IsGap c L u v ∧ cap.emb '' (L \ π.Γ.N) ∈ D.E) :
    ∃ M : MinorModel D.toGraph.toSimpleGraph G.skeleton,
      (∀ (n : π.S) (hn : n ∈ π.Γ.N), π.nodeVertex n ∈
        M.bag ⟨cap.emb n, show cap.emb n ∈ D.V from hDV.symm ▸ mem_image_of_mem cap.emb hn⟩) ∧
      ∃ μ : DrawingEdgeRepresentatives D M, Function.Injective μ.edge := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  let embed (n : π.Γ.N) : D.V := ⟨cap.emb n.val, hDV.symm ▸ mem_image_of_mem cap.emb n.2⟩
  have hBij : Function.Bijective embed := by
    refine ⟨fun u v h => Subtype.ext (cap.isEmbedding.injective (congrArg Subtype.val h)), ?_⟩
    intro n
    obtain ⟨x, hx, hxn⟩ : n.val ∈ cap.emb '' π.Γ.N := hDV ▸ n.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxn⟩
  let equiv := Equiv.ofBijective embed hBij
  let ν : D.V ↪ π.S := equiv.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hνval (n : D.V) : cap.emb (ν n) = n.val := congrArg Subtype.val (equiv.apply_symm_apply n)
  have hνembed (n : π.Γ.N) : ν (embed n) = n.val := congrArg Subtype.val (equiv.symm_apply_apply n)
  have hν : range ν = π.Γ.N := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨n, rfl⟩
      exact (equiv.symm n).2
    · intro n hn
      exact ⟨embed ⟨n, hn⟩, hνembed ⟨n, hn⟩⟩
  choose c L u v hL hInternal hEdge using fun e : D.E => hedge e.val e.2
  have hGapEnds (e : D.E) : closure e.val ∩ D.V = {cap.emb (u e), cap.emb (v e)} := by
    have hdiff : L e \ π.Γ.N = L e \ {u e, v e} := by
      rw [← (hL e).2.2.2]
      tauto_set
    rw [hEdge e, (cap.isClosedEmbedding π.isSurface).closure_image_eq, hdiff,
      closure_sdiff_pair (hL e).2.1, hDV, ← image_inter cap.isEmbedding.injective, (hL e).2.2.2,
      image_pair]
  have hGapNode {c L : Set π.S} {u v x : π.S} (h : π.Γ.IsGap c L u v)
      (hx : x ∈ L ∩ π.Γ.N) : x ∈ tilde c :=
    π.Γ.closure_cell_inter_N h.1 ▸ ⟨h.subset_closure hx.1, hx.2⟩
  have hU (e : D.E) : u e ∈ tilde (c e) :=
    hGapNode (hL e) ((hL e).2.2.2.symm ▸ Or.inl rfl)
  have hV (e : D.E) : v e ∈ tilde (c e) :=
    hGapNode (hL e) ((hL e).2.2.2.symm ▸ Or.inr rfl)
  let left (e : D.E) : D.V := embed ⟨u e, (hL e).left_mem_N⟩
  let right (e : D.E) : D.V := embed ⟨v e, (hL e).right_mem_N⟩
  have hLeft (e : D.E) : ν (left e) = u e := hνembed _
  have hRight (e : D.E) : ν (right e) = v e := hνembed _
  have hNe (e : D.E) : left e ≠ right e :=
    fun h => (hL e).2.1.ne' ((hLeft e).symm.trans ((congrArg ν h).trans (hRight e)))
  have hK : ∀ ⦃s t⦄, D.toGraph.toSimpleGraph.Adj s t →
      ∃ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty ∧ ν s ∈ tilde c ∧ ν t ∈ tilde c := by
    rintro s t ⟨_, edge, he⟩
    let e : D.E := ⟨edge, he.edge_mem⟩
    have hPair : ({s.val, t.val} : Set Z) = {cap.emb (u e), cap.emb (v e)} :=
      he.2.2.2.symm.trans (hGapEnds e)
    have hNode (n : D.V) (hn : n.val ∈ ({s.val, t.val} : Set Z)) : ν n ∈ tilde (c e) := by
      rcases (hPair ▸ hn : n.val ∈ ({cap.emb (u e), cap.emb (v e)} : Set Z)) with h | h
      · exact (cap.isEmbedding.injective ((hνval n).trans h)).symm ▸ hU e
      · exact (cap.isEmbedding.injective ((hνval n).trans h)).symm ▸ hV e
    exact ⟨c e, (hL e).1, hInternal e, hNode s (Or.inl rfl), hNode t (Or.inr rfl)⟩
  have hCells (i : InternalPortrayalCell π) :=
    linkedModels_in_cell_of_redundant_portrayal hT π htrue hw hred i.2.1 i.2.2
  choose N hNP hNR using hCells
  let Mloc (i : InternalPortrayalCell π) : MinorModel (⊤ : SimpleGraph (tilde i.val)) G.skeleton :=
    ⟨(N i).bag, (fun n => ((N i).connected n).mono (fun _ _ h => skeleton_le_of_le (π.cellGraph_le i.val i.2.1) h)),
      (N i).disjoint, fun {_ _} h => by
        obtain ⟨x, hx, y, hy, hxy⟩ := (N i).contact h
        exact ⟨x, hx, y, hy, skeleton_le_of_le (π.cellGraph_le i.val i.2.1) hxy⟩⟩
  obtain ⟨M, hRoot, hContain⟩ :=
    exists_rooted_minor_containing_cell_bags π hdom hnode Mloc hNP hNR _ ν hν hK
  have hModelRoot (n : π.S) (hn : n ∈ π.Γ.N) : π.nodeVertex n ∈ M.bag (embed ⟨n, hn⟩) := by
    have he : ν (embed ⟨n, hn⟩) = n := hνembed ⟨n, hn⟩
    have h := hRoot (embed ⟨n, hn⟩)
    rwa [he] at h
  have contact (e : D.E) : ∃ f ∈ (π.cellGraph (c e)).edgeSet,
      ∃ x ∈ M.bag (left e), ∃ y ∈ M.bag (right e), G.Inc f x ∧ G.Inc f y := by
    let j : InternalPortrayalCell π := ⟨c e, (hL e).1, hInternal e⟩
    have hl : ν (left e) ∈ tilde j.val := (hLeft e).symm ▸ hU e
    have hr : ν (right e) ∈ tilde j.val := (hRight e).symm ▸ hV e
    have hne : (⟨ν (left e), hl⟩ : tilde j.val) ≠ ⟨ν (right e), hr⟩ :=
      fun h => hNe e (ν.injective (congrArg (fun x : tilde j.val => x.val) h))
    obtain ⟨x, hx, y, hy, _, f, hfx, hfy⟩ := (N j).contact hne
    have hf := (π.cellGraph j.val).edge_mem_of_inc hfx
    have hle := π.cellGraph_le j.val j.2.1
    exact ⟨f, hf, x, hContain j _ hl hx, y, hContain j _ hr hy,
      (inc_iff_of_le hle hf).mp hfx, (inc_iff_of_le hle hf).mp hfy⟩
  choose rep hRep x hx y hy hInc using contact
  have hMem (e : D.E) : rep e ∈ G.edgeSet := (π.cellGraph_le (c e) (hL e).1).edgeSet_subset (hRep e)
  have hContact (e : D.E) (n : D.V) (hn : n.val ∈ closure e.val) :
      ∃ z ∈ M.bag n, G.Inc (rep e) z := by
    rcases (hGapEnds e ▸ ⟨hn, n.2⟩ : n.val ∈ ({cap.emb (u e), cap.emb (v e)} : Set Z)) with h | h
    · exact ⟨x e, (show n = left e from Subtype.ext h).symm ▸ hx e, (hInc e).1⟩
    · exact ⟨y e, (show n = right e from Subtype.ext h).symm ▸ hy e, (hInc e).2⟩
  refine ⟨M, hModelRoot, ⟨rep, hMem, hContact⟩, ?_⟩
  intro e e' hEq
  change rep e = rep e' at hEq
  have hCellEq : c e = c e' := by
    by_contra hne
    exact disjoint_left.mp (π.p1_disjoint (c e) (hL e).1 (c e') (hL e').1 hne)
      (hRep e) (hEq.symm ▸ hRep e')
  have hEndsLe (f g : D.E) (h : rep f = rep g) : closure g.val ∩ D.V ⊆ closure f.val ∩ D.V := by
    rintro w ⟨hw, hwD⟩
    let n : D.V := ⟨w, hwD⟩
    obtain ⟨z, hz, hzi⟩ := hContact g n hw
    have hend := ends_eq_of_branch_contact hG (M.disjoint (hNe f)) (hx f) (hy f) (hInc f).1 (hInc f).2
    have hz' : z ∈ ({x f, y f} : Set V) := hend ▸ (h.symm ▸ hzi : z ∈ G.ends (rep f))
    refine (hGapEnds f).symm ▸ ?_
    rcases hz' with hzx | hzy
    · have hn : n = left f := by
        by_contra hne
        exact disjoint_left.mp (M.disjoint hne) hz (hzx.symm ▸ hx f)
      exact Or.inl (congrArg Subtype.val hn)
    · have hn : n = right f := by
        by_contra hne
        exact disjoint_left.mp (M.disjoint hne) hz (hzy.symm ▸ hy f)
      exact Or.inr (congrArg Subtype.val hn)
  have hPair := (hGapEnds e).symm.trans ((subset_antisymm (hEndsLe e' e hEq.symm)
    (hEndsLe e e' hEq)).trans (hGapEnds e'))
  have hSame : π.Γ.IsGap (c e) (L e') (u e) (v e) := by
    rcases pair_eq_pair_iff.mp hPair with h | h
    · have hu := cap.isEmbedding.injective h.1
      have hv := cap.isEmbedding.injective h.2
      exact hCellEq.symm ▸ hu.symm ▸ hv.symm ▸ hL e'
    · have hu := cap.isEmbedding.injective h.1
      have hv := cap.isEmbedding.injective h.2
      exact hCellEq.symm ▸ hu.symm ▸ hv.symm ▸ (hL e').symm
  obtain ⟨L₀, _, hUnique⟩ := hgap (c e) (hL e).1 (hInternal e) (u e) (hU e) (v e) (hV e) (hL e).2.1.ne'
  have hLEq := (hUnique (L e) ⟨hL e, (hEdge e) ▸ e.2⟩).trans
    (hUnique (L e') ⟨hSame, (hEdge e') ▸ e'.2⟩).symm
  apply Subtype.ext
  rw [hEdge e, hEdge e', hLEq]

end Paper2.ExtDT2014
