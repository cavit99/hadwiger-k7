module

public import Paper2.ExtHT2018.ExpandedCircuits
public import Paper2.Surfaces.TriangularDisks

/-! A circuit with fewer than four vertices is an induced triangle. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {V : Type} [Finite V] {G : SimpleGraph V} {C : G.Subgraph}

/-- Every circuit has at least three vertices, and a circuit on three
vertices is the induced subgraph on a triangle. -/
theorem IsCircuit.exists_triangle_of_ncard_lt_four (hC : IsCircuit C)
    (hsmall : C.verts.ncard < 4) :
    ∃ a b c, C.Adj a b ∧ C.Adj b c ∧ C.Adj c a ∧ C = inducedSubgraph G {a,b,c} := by
  classical
  have hC' := hC
  obtain ⟨r,p,_,hpC⟩ := hC'
  have hr : r ∈ C.verts := hpC ▸ (Walk.mem_verts_toSubgraph p).mpr p.start_mem_support
  obtain ⟨b,c,hbc,H⟩ := exists_two_disk_neighbours hC r hr
  have hrb := (H b).mpr (Or.inl rfl)
  have hrc := (H c).mpr (Or.inr rfl)
  have hsub : ({r,b,c} : Set V) ⊆ C.verts := by
    rintro _ (rfl | rfl | rfl)
    · exact hr
    · exact hrb.snd_mem
    · exact hrc.snd_mem
  have hcard : ({r,b,c} : Set V).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨r,b,c,hrb.ne,hrc.ne,hbc,rfl⟩
  have hverts : ({r,b,c} : Set V) = C.verts :=
    Set.eq_of_subset_of_ncard_le hsub (by omega)
  obtain ⟨s,t,hst,hB⟩ := exists_two_disk_neighbours hC b hrb.snd_mem
  have hB' : C.Adj b c := by
    have hs := (hB s).mpr (Or.inl rfl)
    have ht := (hB t).mpr (Or.inr rfl)
    have hex {x : V} (hx : C.Adj b x) : x = r ∨ x = c := by
      have hm : x ∈ ({r,b,c} : Set V) := hverts.symm ▸ hx.snd_mem
      rcases hm with h | h | h
      · exact Or.inl h
      · exact (hx.ne h.symm).elim
      · exact Or.inr h
    rcases hex hs with h | h
    · exact ((hex ht).resolve_left (fun h' => hst (h.trans h'.symm))) ▸ ht
    · exact h ▸ hs
  refine ⟨r,b,c,hrb,hB',hrc.symm,?_⟩
  let T : G.Subgraph := inducedSubgraph G {r,b,c}
  change C = T
  refine le_antisymm (show C ≤ T from ⟨hverts.ge,?_⟩) (show T ≤ C from ⟨hverts.le,?_⟩)
  · intro x y h
    exact ⟨hverts.symm ▸ h.fst_mem,hverts.symm ▸ h.snd_mem,C.adj_sub h⟩
  · rintro x y ⟨hx,hy,h⟩
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact (h.ne rfl).elim
      | exact hrb | exact hrb.symm | exact hrc | exact hrc.symm | exact hB' | exact hB'.symm

end Paper2.Surfaces.HegdeThomas
