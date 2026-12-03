module

public import Paper2.ExtDT2014.CellDrawing
public import Paper2.ExtDT2014.LinkedCells
import GraphMinor.GM17.Section2

@[expose] public section

namespace Paper2.ExtDT2014

open GraphMinor GraphMinor.GM17 GraphMinor.Surface Set

/-- The internal cells of a portrayal, indexed without their border cells. -/
abbrev InternalPortrayalCell {V E : Type} {G : Hypergraph V E} (π : Portrayal G) :=
  {c : Set π.S // c ∈ π.Γ.C ∧ ¬ (c ∩ bd π.S).Nonempty}

/-- Glue a specified family of cell models while retaining every local
branch bag inside the corresponding global branch bag. -/
theorem exists_rooted_minor_containing_cell_bags {V E W : Type} {G : Hypergraph V E}
    (π : Portrayal G) (hdom : π.domγ = π.Γ.N)
    (hnode : ∀ n ∈ π.Γ.N, ∃ c ∈ π.Γ.C, n ∈ tilde c)
    (L : ∀ c : InternalPortrayalCell π, MinorModel (⊤ : SimpleGraph (tilde c.val)) G.skeleton)
    (hLP : ∀ c n, (L c).bag n ⊆ (π.cellGraph c.val).vertexSet)
    (hLR : ∀ c n, π.nodeVertex n.val ∈ (L c).bag n)
    (K : SimpleGraph W) (ν : W ↪ π.S) (hν : range ν = π.Γ.N)
    (hK : ∀ ⦃n m⦄, K.Adj n m →
      ∃ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty ∧ ν n ∈ tilde c ∧ ν m ∈ tilde c) :
    ∃ M : MinorModel K G.skeleton, (∀ n, π.nodeVertex (ν n) ∈ M.bag n) ∧
      ∀ (c : InternalPortrayalCell π) (n : W) (hn : ν n ∈ tilde c.val),
        (L c).bag ⟨ν n, hn⟩ ⊆ M.bag n := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  have hmem (n : W) : ν n ∈ π.domγ := hdom ▸ hν ▸ mem_range_self n
  let I := InternalPortrayalCell π
  let B (i : I) : Set W := {n | ν n ∈ tilde i.val}
  let P (i : I) : Set V := (π.cellGraph i.val).vertexSet
  let loc : W ↪ V := ⟨fun n => π.nodeVertex (ν n), fun a b h =>
    ν.injective (π.nodeVertex_injOn (hmem a) (hmem b) h)⟩
  let M (i : I) : MinorModel (⊤ : SimpleGraph (B i)) G.skeleton := by
    let f (x : B i) : tilde i.val := ⟨ν x.val, x.2⟩
    have hf : Function.Injective f := fun _ _ h =>
      Subtype.ext (ν.injective (congrArg (fun x : tilde i.val => x.val) h))
    exact ⟨fun x => (L i).bag (f x), fun x => (L i).connected (f x),
      fun _ _ h => (L i).disjoint (fun he => h (hf he)),
      fun {x y} h => (L i).contact (show f x ≠ f y from fun he => h.ne (hf he))⟩
  have hP (i : I) (n : B i) : (M i).bag n ⊆ P i := hLP i ⟨ν n.val, n.2⟩
  have hr (i : I) (n : B i) : loc n.val ∈ (M i).bag n := hLR i ⟨ν n.val, n.2⟩
  have hboundary (i : I) : loc ⁻¹' P i ⊆ B i := by
    intro n hn
    change ν n ∈ tilde i.val
    have hnN : ν n ∈ π.Γ.N := hdom ▸ hmem n
    obtain ⟨c, hc, hnc⟩ := hnode (ν n) hnN
    by_cases he : c = i.val
    · exact he ▸ hnc
    have hncG : π.nodeVertex (ν n) ∈ (π.cellGraph c).vertexSet :=
      π.p2 c hc (ν n) ⟨hnc, hmem n⟩
    have hother : π.nodeVertex (ν n) ∈ π.otherVertices i.val := ⟨c, hc, he, hncG⟩
    obtain ⟨m, hm, heq⟩ := π.p5 i.val i.2.1 i.2.2 _ hn hother
    have hnm : m = ν n := π.nodeVertex_injOn hm.2 (hmem n) heq
    exact hnm ▸ hm.1
  have hshare (i j : I) (hij : i ≠ j) : P i ∩ P j ⊆ loc '' (B i ∩ B j) := by
    rintro x ⟨hxi, hxj⟩
    have hc : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    have hi := π.p5 i.val i.2.1 i.2.2 x hxi ⟨j.val, j.2.1, hc.symm, hxj⟩
    have hj := π.p5 j.val j.2.1 j.2.2 x hxj ⟨i.val, i.2.1, hc, hxi⟩
    have hx : x ∈ π.gammaImage (tilde i.val ∩ tilde j.val) := by
      rw [π.gammaImage_inter]
      exact ⟨hi, hj⟩
    obtain ⟨n, hn, rfl⟩ := hx
    obtain ⟨w, rfl⟩ : n ∈ range ν := hν.symm ▸ π.Γ.tilde_subset_N i.2.1 hn.1.1
    exact ⟨w, hn.1, rfl⟩
  have hcell (n m : W) (hnm : K.Adj n m) : ∃ i, n ∈ B i ∧ m ∈ B i := by
    obtain ⟨c, hc, hi, hn, hm⟩ := hK hnm
    exact ⟨⟨c, hc, hi⟩, hn, hm⟩
  exact ⟨minorModel_of_linkedCells loc B P M hP hr hboundary hshare
    (fun {n m} hnm => hcell n m hnm), fun n => Or.inl rfl,
    fun c n hn _ hx => Or.inr (mem_iUnion₂.mpr ⟨c, hn, hx⟩)⟩

/-- Glue rooted models in the internal cells for a graph whose vertices
are the painting nodes and whose edges each belong to an internal cell. -/
theorem exists_rooted_minor_of_linked_portrayal {V E W : Type} {G : Hypergraph V E}
    (π : Portrayal G) (hdom : π.domγ = π.Γ.N)
    (hnode : ∀ n ∈ π.Γ.N, ∃ c ∈ π.Γ.C, n ∈ tilde c)
    (hlink : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty →
      ∃ M : MinorModel (⊤ : SimpleGraph (tilde c)) G.skeleton,
        (∀ n, M.bag n ⊆ (π.cellGraph c).vertexSet) ∧
        ∀ n, π.nodeVertex n.val ∈ M.bag n)
    (K : SimpleGraph W) (ν : W ↪ π.S) (hν : range ν = π.Γ.N)
    (hK : ∀ ⦃n m⦄, K.Adj n m →
      ∃ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty ∧ ν n ∈ tilde c ∧ ν m ∈ tilde c) :
    ∃ M : MinorModel K G.skeleton, ∀ n, π.nodeVertex (ν n) ∈ M.bag n := by
  have hL (c : InternalPortrayalCell π) := hlink c.val c.2.1 c.2.2
  choose L hLP hLR using hL
  obtain ⟨M, hR, _⟩ := exists_rooted_minor_containing_cell_bags π hdom hnode L hLP hLR K ν hν hK
  exact ⟨M, hR⟩

/-- Rooted clique models inside the internal cells of a portrayal realise
the entire internal-cell drawing as a minor of the underlying graph. -/
theorem exists_drawnMinor_of_linked_portrayal {V E : Type} {G : Hypergraph V E}
    (π : Portrayal G) (hdom : π.domγ = π.Γ.N)
    (hnode : ∀ n ∈ π.Γ.N, ∃ c ∈ π.Γ.C, n ∈ tilde c)
    (hlink : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty →
      ∃ M : MinorModel (⊤ : SimpleGraph (tilde c)) G.skeleton,
        (∀ n, M.bag n ⊆ (π.cellGraph c).vertexSet) ∧
        ∀ n, π.nodeVertex n.val ∈ M.bag n) :
    ∃ D : Drawing π.S, D.V = π.Γ.N ∧ IsMinor D.toGraph.toSimpleGraph G.skeleton := by
  let : T2Space π.S := π.isSurface.2.1
  obtain ⟨D, hVD, edge, hEdge⟩ := exists_internalCellDrawing π.Γ
  let ν : D.V ↪ π.S := ⟨Subtype.val, Subtype.val_injective⟩
  have hν : range ν = π.Γ.N := by
    change range (Subtype.val : D.V → π.S) = π.Γ.N
    exact Subtype.range_val.trans hVD
  have hK : ∀ ⦃n m⦄, D.toGraph.toSimpleGraph.Adj n m →
      ∃ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty ∧ ν n ∈ tilde c ∧ ν m ∈ tilde c := by
    rintro n m ⟨_, f, hf⟩
    let k := edge.symm ⟨f, hf.edge_mem⟩
    have hk : closure f ∩ D.V = k.val.2 := by
      simpa only [k, Equiv.apply_symm_apply] using (hEdge k).2
    have hf' : closure f ∩ D.V = {n.val, m.val} := hf.2.2.2
    have hpair : ({n.val, m.val} : Set π.S) ⊆ tilde k.val.1 :=
      (hf'.symm.trans hk).symm ▸ k.2.2.2.1
    exact ⟨k.val.1, k.2.1, k.2.2.1, hpair (mem_insert _ _), hpair (mem_insert_of_mem _ rfl)⟩
  obtain ⟨M, _⟩ := exists_rooted_minor_of_linked_portrayal π hdom hnode hlink _ ν hν hK
  exact ⟨D, hVD, ⟨M⟩⟩

end Paper2.ExtDT2014
