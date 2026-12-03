module

public import Paper2.HighTangle.ReceiverShellSides

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.GM16

variable {n : ℕ}

private theorem receiverShell_walk_info (H : WallRectangle n) {u v : WallVertex n}
    (P : (sphereWallSimpleGraph n).Walk u v) (hP : ∀ x ∈ P.support, x ∈ H.interiorᶜ) :
    ∃ Q : H.receiverShell.Walk ⟨u, hP _ P.start_mem_support⟩ ⟨v, hP _ P.end_mem_support⟩,
      Q.support.map Subtype.val = P.support ∧
      (P.IsPath → Q.IsPath) := by
  let Q := P.induce H.interiorᶜ hP
  let f := (SimpleGraph.Embedding.induce (G := sphereWallSimpleGraph n) H.interiorᶜ).toHom
  have hEq : Q.map f = P := Walk.map_induce ..
  have hSupport : Q.support.map Subtype.val = P.support := by
    change Q.support.map f = P.support
    simp [← Walk.support_map, hEq]
    rfl
  refine ⟨Q, hSupport, ?_⟩
  intro h
  exact (Walk.isPath_def Q).2 (List.Nodup.of_map Subtype.val (hSupport.symm ▸ h.support_nodup))

/-- The inward and outward detours used to orient the outer ring survive
the deletion of the hole. The inward one lies in the connected upper
box, apart from its two feet on the ring. -/
theorem WallRectangle.receiverShell_detours (R H : WallRectangle n)
    (space : H.top.val + 1 < R.top.val) :
    ∃ (a : ℕ) (_left : R.left + 1 < a) (_right : a + 3 < R.right)
      (foot : Fin 4 → ↥H.interiorᶜ)
      (P : H.receiverShell.Walk (foot 1) (foot 3))
      (Q : H.receiverShell.Walk (foot 0) (foot 2)),
      (∀ i, (foot i).val.1.val = a + i.val ∧ (foot i).val.2 = R.top) ∧
      P.IsPath ∧ Q.IsPath ∧ Disjoint (walkVertices P) (walkVertices Q) ∧
      walkInterior P ⊆ R.receiverUpperBox H ∧
      walkInterior Q ⊆ {v | R.top < v.val.2} := by
  obtain ⟨a, ha, hb, parity⟩ := R.alternating_feet
  have hright : R.right < 2 * n + 1 := by have := R.right_bound; omega
  let F (i : Fin 4) : WallVertex n := (⟨a + i.val, by have := i.isLt; omega⟩, R.top)
  have fKeep (i : Fin 4) : F i ∈ H.interiorᶜ := by
    intro hi
    have hp : R.top.val < H.top.val := hi.2.2.2
    omega
  let foot (i : Fin 4) : ↥H.interiorᶜ := ⟨F i, fKeep i⟩
  obtain ⟨P₀, Q₀, hP₀, hQ₀, apart, inward, outward⟩ :=
    wall_alternating_top_detours ha hb hright H.top R.top space R.above parity
  have keepP (v : WallVertex n) (hv : v ∈ P₀.support) : v ∈ H.interiorᶜ := by
    by_cases h : v ∈ ({F 1, F 3} : Set (WallVertex n))
    · exact h.elim (fun eq => eq.symm ▸ fKeep 1) (fun eq => eq.symm ▸ fKeep 3)
    · exact fun hi => hi.2.2.2.not_ge (inward ⟨hv, h⟩).2.2.1.le
  have keepQ (v : WallVertex n) (hv : v ∈ Q₀.support) : v ∈ H.interiorᶜ := by
    by_cases h : v ∈ ({F 0, F 2} : Set (WallVertex n))
    · exact h.elim (fun eq => eq.symm ▸ fKeep 0) (fun eq => eq.symm ▸ fKeep 2)
    · intro hi
      have hp : R.top.val < v.2.val := outward ⟨hv, h⟩
      have hq : v.2.val < H.top.val := hi.2.2.2
      omega
  obtain ⟨P, hP, isP⟩ := receiverShell_walk_info H P₀ keepP
  obtain ⟨Q, hQ, isQ⟩ := receiverShell_walk_info H Q₀ keepQ
  have pMem (v : ↥H.interiorᶜ) (hv : v ∈ walkVertices P) : v.val ∈ walkVertices P₀ := by
    change v.val ∈ P₀.support
    exact hP ▸ List.mem_map.2 ⟨v, hv, rfl⟩
  have qMem (v : ↥H.interiorᶜ) (hv : v ∈ walkVertices Q) : v.val ∈ walkVertices Q₀ := by
    change v.val ∈ Q₀.support
    exact hQ ▸ List.mem_map.2 ⟨v, hv, rfl⟩
  refine ⟨a, ha, hb, foot, P, Q, fun _ => ⟨rfl, rfl⟩, isP hP₀, isQ hQ₀, ?_, ?_, ?_⟩
  · exact disjoint_left.2 fun v hv hw => disjoint_left.1 apart (pMem v hv) (qMem v hw)
  · intro v hv
    have hh := inward ⟨pMem v hv.1, fun h => hv.2
      (h.imp (fun he => Subtype.ext he) (fun he => Subtype.ext he))⟩
    exact ⟨hh.1, hh.2.1, hh.2.2.1.le, hh.2.2.2⟩
  · intro v hv
    exact outward ⟨qMem v hv.1, fun h => hv.2
      (h.imp (fun he => Subtype.ext he) (fun he => Subtype.ext he))⟩

end Paper2.HighTangle
