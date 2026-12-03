module

public import Paper2.ExtDT2014.CellDrawing
public import Paper2.ExtDT2014.LinkedCells
import GraphMinor.GM17.Section2

@[expose] public section

namespace Paper2.ExtDT2014

open GraphMinor GraphMinor.GM17 GraphMinor.Surface Set

/-- Rooted clique models inside the internal cells of a portrayal realise
the entire internal-cell drawing as a minor of the underlying graph.
The selected boundary vertex of each cell is kept in its own branch set. -/
theorem exists_drawnMinor_of_linked_portrayal {V E : Type} {G : Hypergraph V E}
    (π : Portrayal G) (hdom : π.domγ = π.Γ.N)
    (hnode : ∀ n ∈ π.Γ.N, ∃ c ∈ π.Γ.C, n ∈ tilde c)
    (hlink : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty →
      ∃ M : MinorModel (⊤ : SimpleGraph (tilde c)) G.skeleton,
        (∀ n, M.bag n ⊆ (π.cellGraph c).vertexSet) ∧
        ∀ n, π.nodeVertex n.val ∈ M.bag n) :
    ∃ D : Drawing π.S, D.V = π.Γ.N ∧ IsMinor D.toGraph.toSimpleGraph G.skeleton := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  obtain ⟨D, hVD, edge, hEdge⟩ := exists_internalCellDrawing π.Γ
  let I := {c : Set π.S // c ∈ π.Γ.C ∧ ¬ (c ∩ bd π.S).Nonempty}
  let B (i : I) : Set D.V := {n | n.val ∈ tilde i.val}
  let P (i : I) : Set V := (π.cellGraph i.val).vertexSet
  let loc : D.V ↪ V := ⟨fun n => π.nodeVertex n.val, fun a b h =>
    Subtype.ext (π.nodeVertex_injOn ((hVD.trans hdom.symm) ▸ a.2) ((hVD.trans hdom.symm) ▸ b.2) h)⟩
  have hM (i : I) :
      ∃ M : MinorModel (⊤ : SimpleGraph (B i)) G.skeleton,
        (∀ n, M.bag n ⊆ P i) ∧ ∀ n, loc n.val ∈ M.bag n := by
    obtain ⟨M, hP, hroot⟩ := hlink i.val i.2.1 i.2.2
    let f (x : B i) : tilde i.val := ⟨x.val.val, x.2⟩
    have hf : Function.Injective f := fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun x : tilde i.val => x.val) h))
    let M' : MinorModel (⊤ : SimpleGraph (B i)) G.skeleton :=
      ⟨fun x => M.bag (f x), fun x => M.connected (f x),
        fun _ _ h => M.disjoint (fun he => h (hf he)),
        fun {x y} h => M.contact (show f x ≠ f y from fun he => h.ne (hf he))⟩
    exact ⟨M', fun n => hP (f n), fun n => hroot (f n)⟩
  choose M hP hr using hM
  have hboundary (i : I) : loc ⁻¹' P i ⊆ B i := by
    intro n hn
    change n.val ∈ tilde i.val
    have hnN : n.val ∈ π.Γ.N := hVD ▸ n.2
    obtain ⟨c, hc, hnc⟩ := hnode n.val hnN
    by_cases he : c = i.val
    · exact he ▸ hnc
    have hncG : π.nodeVertex n.val ∈ (π.cellGraph c).vertexSet :=
      π.p2 c hc n.val ⟨hnc, hdom.symm ▸ hnN⟩
    have hother : π.nodeVertex n.val ∈ π.otherVertices i.val := ⟨c, hc, he, hncG⟩
    obtain ⟨m, hm, heq⟩ := π.p5 i.val i.2.1 i.2.2 _ hn hother
    have hnm : m = n.val := π.nodeVertex_injOn hm.2 (hdom.symm ▸ hnN) heq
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
    exact ⟨⟨n, hVD.symm ▸ π.Γ.tilde_subset_N i.2.1 hn.1.1⟩, hn.1, rfl⟩
  have hK : ∀ ⦃n m⦄, D.toGraph.toSimpleGraph.Adj n m → ∃ i, n ∈ B i ∧ m ∈ B i := by
    rintro n m ⟨_, f, hf⟩
    let k := edge.symm ⟨f, hf.edge_mem⟩
    have hk : closure f ∩ D.V = k.val.2 := by
      simpa only [k, Equiv.apply_symm_apply] using (hEdge k).2
    have hf' : closure f ∩ D.V = {n.val, m.val} := hf.2.2.2
    have hpair : ({n.val, m.val} : Set π.S) ⊆ tilde k.val.1 :=
      (hf'.symm.trans hk).symm ▸ k.2.2.2.1
    exact ⟨⟨k.val.1, k.2.1, k.2.2.1⟩, hpair (mem_insert _ _), hpair (mem_insert_of_mem _ rfl)⟩
  exact ⟨D, hVD, ⟨minorModel_of_linkedCells loc B P M hP hr hboundary hshare hK⟩⟩

end Paper2.ExtDT2014
