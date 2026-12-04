module

public import Paper2.HighTangle.CleanDiscLayout
public import Paper2.HighTangle.CleanDiscWallDrawing

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GM16

variable {n : ℕ}

/-- Carve out the strict interior of the gateway rectangle, retaining its
entire boundary and every outer working ring. -/
def WallRectangle.receiverShell (R : WallRectangle n) : SimpleGraph ↥R.interiorᶜ :=
  (sphereWallSimpleGraph n).induce R.interiorᶜ

/-- A top-row gateway uses the column without an upward brick edge. Its
downward edge, if present, is removed by the hole. -/
def WallRectangle.receiverGateway (R : WallRectangle n) (a : ℕ) (ha : a < 2 * n + 1) : ↥R.interiorᶜ :=
  ⟨(⟨a, ha⟩, R.top), fun h => (lt_irrefl R.top) h.2.2.2⟩

theorem WallRectangle.receiverGateway_degree (R : WallRectangle n) {a : ℕ}
    (hL : R.left + 1 < a) (hR : a < R.right) (hParity : ¬ Even (a + R.top.val)) :
    degree R.receiverShell (R.receiverGateway a (by have hr := R.right_bound; omega)) ≤ 2 := by
  let g := R.receiverGateway a (by have hr := R.right_bound; omega)
  let l := R.receiverGateway (a - 1) (by have hr := R.right_bound; omega)
  let r := R.receiverGateway (a + 1) (by have hr := R.right_bound; omega)
  have hN : R.receiverShell.neighborSet g ⊆ {l, r} := by
    intro v hv
    have hh : (sphereWallSimpleGraph n).Adj g.val v.val := hv
    rcases hh with ⟨hrow, hcol | hcol⟩ | ⟨hcol, ⟨hrow, hEven⟩ | ⟨hrow, hEven⟩⟩
    · right
      exact Subtype.ext (Prod.ext (Fin.ext hcol.symm) hrow.symm)
    · left
      apply Subtype.ext
      exact Prod.ext (Fin.ext (by change v.val.1.val = a - 1; change v.val.1.val + 1 = a at hcol; omega)) hrow.symm
    · exact (hParity hEven).elim
    · have hBelow := R.inside_height
      have hvcol : a = v.val.1.val := congrArg Fin.val hcol
      exact (v.2 ⟨by omega, by omega,
        by change v.val.2.val + 1 = R.top.val at hrow; omega,
        by change v.val.2.val + 1 = R.top.val at hrow; omega⟩).elim
  have h := ncard_le_ncard hN
  calc
    degree R.receiverShell g = (R.receiverShell.neighborSet g).ncard := rfl
    _ ≤ ({l, r} : Set ↥R.interiorᶜ).ncard := h
    _ ≤ 2 := by simpa only [ncard_singleton] using ncard_insert_le l ({r} : Set ↥R.interiorᶜ)

private theorem shell_walk_support (R : WallRectangle n) {a b : WallVertex n}
    (P : (sphereWallSimpleGraph n).Walk a b) (hp : ∀ v ∈ P.support, v ∈ R.interiorᶜ) :
    walkVertices (P.induce R.interiorᶜ hp) = Subtype.val ⁻¹' walkVertices P := by
  let I := (SimpleGraph.Embedding.induce (G := sphereWallSimpleGraph n) R.interiorᶜ).toHom
  have h : (P.induce R.interiorᶜ hp).support.map I = P.support := by
    rw [← Walk.support_map, show (P.induce R.interiorᶜ hp).map I = P from Walk.map_induce ..]
    rfl
  ext v
  constructor
  · intro hv
    change v.val ∈ P.support
    rw [← h]
    exact List.mem_map.2 ⟨v, hv, rfl⟩
  · intro hv
    change v.val ∈ P.support at hv
    rw [← h] at hv
    obtain ⟨u, hu, he⟩ := List.mem_map.1 hv
    exact (Subtype.ext he) ▸ hu

/-- Every ring whose rectangular bands surround the hole survives as a
literal cycle in the shell. The entire top-row interval is retained. -/
theorem WallRectangle.receiverShell_cycle (R H : WallRectangle n) (hR : R = H ∨ R.contains H) :
    ∃ a : ↥H.interiorᶜ, ∃ C : H.receiverShell.Walk a a, C.IsCycle ∧
      (∀ v : ↥H.interiorᶜ, (v.val.2 = R.bottom ∨ v.val.2 = R.top) →
        R.left + 1 ≤ v.val.1.val → v.val.1.val ≤ R.right → v ∈ walkVertices C) ∧
      ∀ v ∈ walkVertices C,
        R.left ≤ v.val.1.val ∧ v.val.1.val ≤ R.right + 1 ∧ R.bottom ≤ v.val.2 ∧ v.val.2 ≤ R.top ∧
        (v.val.2 = R.bottom ∨ v.val.2 = R.top ∨ v.val.1.val ≤ R.left + 1 ∨ R.right ≤ v.val.1.val) := by
  obtain ⟨C, hC, hRow, hBand⟩ := wall_rectangle_cycle (l := R.left) (by have := R.width; omega) R.right_bound
    R.bottom R.top (by have := R.inside_height; omega)
  have hOut : ∀ v ∈ C.support, v ∈ H.interiorᶜ := by
    intro v hv hI
    have h := hBand (show v ∈ walkVertices C from hv)
    rcases hR with rfl | ⟨hl, hr, hb, ht⟩
    · rcases h.2.2.2.2 with hb | ht | hl | hr
      · exact hI.2.2.1.ne' hb
      · exact hI.2.2.2.ne ht
      · exact hI.1.not_ge hl
      · exact hI.2.1.not_ge hr
    · rcases h.2.2.2.2 with hb' | ht' | hl' | hr'
      · exact ((hb.trans hI.2.2.1).ne') hb'
      · exact ((hI.2.2.2.trans ht).ne) ht'
      · exact (hl.trans (Nat.lt_of_succ_lt hI.1)).not_ge hl'
      · exact (hI.2.1.trans (Nat.lt_of_succ_lt hr)).not_ge hr'
  let P := C.induce H.interiorᶜ hOut
  have hP : P.IsCycle := (Walk.isCycle_map_iff_of_injective
    (SimpleGraph.Embedding.induce (G := sphereWallSimpleGraph n) H.interiorᶜ).injective).1 (by
      change (P.map (SimpleGraph.Embedding.induce (G := sphereWallSimpleGraph n) H.interiorᶜ).toHom).IsCycle
      rw [Walk.map_induce]
      exact hC)
  have hPV : walkVertices P = Subtype.val ⁻¹' walkVertices C := shell_walk_support H C hOut
  refine ⟨_, P, hP, ?_, ?_⟩
  · intro v hRow' hlo hhi
    have h : v ∈ Subtype.val ⁻¹' walkVertices C := hRow ⟨hRow', hlo, hhi⟩
    exact hPV.symm ▸ h
  · intro v hv
    have hw : v ∈ Subtype.val ⁻¹' walkVertices C := hPV ▸ hv
    exact hBand hw

/-- The hole does not affect any two-column strip starting at its top row.
Separate strips provide disjoint rails with prescribed bottom and top
columns. -/
theorem WallRectangle.receiverShell_strips (R : WallRectangle n) {q : ℕ}
    (col : Fin q → ℕ) (offset : Fin q → Fin 2) (top : Fin n) (above : R.top ≤ top)
    (hcol : ∀ i, col i + 1 < 2 * n + 1)
    (hApart : Pairwise fun i j => col i + 1 < col j ∨ col j + 1 < col i) :
    ∃ (endpoint : Fin q → ↥R.interiorᶜ)
      (P : ∀ i, R.receiverShell.Walk
        (R.receiverGateway (col i + (offset i).val) (by have := hcol i; have := (offset i).isLt; omega))
        (endpoint i)),
      (∀ i, (P i).IsPath ∧ (endpoint i).val.2 = top) ∧
      Pairwise (fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j))) ∧
      ∀ i v, v ∈ walkVertices (P i) →
        col i ≤ v.val.1.val ∧ v.val.1.val ≤ col i + 1 ∧ R.top ≤ v.val.2 ∧ v.val.2 ≤ top := by
  classical
  choose Q hQ hBand using fun i => wall_strip_path (hcol i) R.top top above (offset i)
  have hOut (i : Fin q) : ∀ v ∈ (Q i).support, v ∈ R.interiorᶜ := by
    intro v hv hh
    exact hh.2.2.2.not_ge (hBand i v hv).2.2.1
  let endpoint (i : Fin q) : ↥R.interiorᶜ := ⟨(⟨col i + (offset i).val, by
    have := hcol i; have := (offset i).isLt; omega⟩, top), hOut i _ (Q i).end_mem_support⟩
  let P (i : Fin q) := (Q i).induce R.interiorᶜ (hOut i)
  have hPV (i : Fin q) : walkVertices (P i) = Subtype.val ⁻¹' walkVertices (Q i) :=
    shell_walk_support R (Q i) (hOut i)
  have hPath (i : Fin q) : (P i).IsPath := (Walk.isPath_map_iff_of_injective
    (SimpleGraph.Embedding.induce (G := sphereWallSimpleGraph n) R.interiorᶜ).injective).1 (by
      change ((P i).map (SimpleGraph.Embedding.induce (G := sphereWallSimpleGraph n) R.interiorᶜ).toHom).IsPath
      rw [Walk.map_induce]
      exact hQ i)
  have band (i : Fin q) (v : ↥R.interiorᶜ) (hv : v ∈ walkVertices (P i)) := by
    have hw : v ∈ Subtype.val ⁻¹' walkVertices (Q i) := hPV i ▸ hv
    exact hBand i v.val hw
  refine ⟨endpoint, P, fun i => ⟨hPath i, rfl⟩, ?_, band⟩
  intro i j hne
  refine Set.disjoint_left.2 ?_
  intro v hv hw
  have hi := band i v hv
  have hj := band j v hw
  exact (hApart hne).elim (fun h => h.not_ge (hj.1.trans hi.2.1)) (fun h => h.not_ge (hi.1.trans hj.2.1))

end Paper2.HighTangle
