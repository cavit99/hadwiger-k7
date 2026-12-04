module

public import Paper2.ExtKNTW18.Configurations
public import Mathlib.Combinatorics.Graph.Simple
import GraphMinor.GM09.Section11b

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

/-- The leap-upgrade obligation for the simple host graphs in the
deep-nest application. -/
def LeapUpgradeAtDepth25Simple : Prop :=
  ∀ {V E : Type} {s : ℕ} (S : Society V E), S.G.Simple → 25 ≤ s → S.IsKConnected 6 →
    IsNestedSociety S s → ExtLinkages.LeapOfFive S →
    IsNearlyRural S ∨
      (∃ (C : Graph V E) (U : Society V E), IsTriangle S.G C ∧
        U.G = S.G.deleteEdges E(C) ∧ U.Ω = S.Ω ∧ U.IsRuralSociety) ∨
      HasSocietyObstruction S

/-- A triangle in a simple host contains every host edge between its
vertices. Deleting its edge set therefore removes all three adjacencies. -/
theorem triangle_edges_eq_induced_edges {V E : Type} {G C : Graph V E}
    (hG : G.Simple) (hC : IsTriangle G C) : E(C) = E(G.induce V(C)) := by
  have hle := hC.1.1
  obtain ⟨a, b, c, e₁, e₂, e₃, _, _, _, _, _, _, hV, _, hl₁, hl₂, hl₃⟩ :=
    hC.exists_verts_and_edges
  apply subset_antisymm
  · intro e he
    obtain ⟨x, y, hxy⟩ := C.exists_isLink_of_mem_edgeSet he
    exact (show (G.induce V(C)).IsLink e x y from
      ⟨hxy.mono hle, hxy.left_mem, hxy.right_mem⟩).edge_mem
  · intro e he
    obtain ⟨x, y, hxy⟩ := (G.induce V(C)).exists_isLink_of_mem_edgeSet he
    obtain ⟨h, hx, hy⟩ := hxy
    have add {f : E} (hf : C.IsLink f x y) : e ∈ E(C) :=
      (hG.eq_of_isLink h (hf.mono hle)).symm ▸ hf.edge_mem
    rw [hV] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact (hG.toLoopless.not_isLoopAt _ _ h).elim
      | exact add hl₁
      | exact add hl₁.symm
      | exact add hl₂
      | exact add hl₂.symm
      | exact add hl₃
      | exact add hl₃.symm

end Paper2.ExtKNTW18Leaps
