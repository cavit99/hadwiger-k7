module

public import Paper2.CylinderBagPartition
public import Paper2.CylinderContacts
public import Paper2.RootedCylinderMinor

/-! Connected amalgamation of the rooted bags across consecutive layers. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {m t : ℕ}

private theorem connected_chain {H : SimpleGraph V} (hn : 0 < m)
    (part : Fin m → Set V) (p : Fin (m + 1) → V)
    (hconn : ∀ i, (H.induce (part i)).Connected)
    (left : ∀ i, p i.castSucc ∈ part i) (right : ∀ i, p i.succ ∈ part i) :
    (H.induce (⋃ i, part i)).Connected := by
  let all := ⋃ i, part i
  have hP (j : Fin (m + 1)) : p j ∈ all := by
    apply Fin.lastCases (motive := fun j => p j ∈ all) _ _ j
    · let i : Fin m := ⟨m - 1, by omega⟩
      have he : i.succ = Fin.last m := Fin.ext (by change m - 1 + 1 = m; omega)
      rw [← he]
      exact Set.mem_iUnion.mpr ⟨i, right i⟩
    · intro i
      exact Set.mem_iUnion.mpr ⟨i, left i⟩
  let u (j : Fin (m + 1)) : all := ⟨p j, hP j⟩
  let incl (i : Fin m) := H.induceHomOfLE (Set.subset_iUnion part i)
  have path (i : Fin (m + 1)) : (H.induce all).Reachable (u 0) (u i) := by
    induction i using Fin.induction with
    | zero => exact Reachable.rfl
    | succ i ih =>
      exact ih.trans (((hconn i).preconnected ⟨p i.castSucc, left i⟩ ⟨p i.succ, right i⟩).map (incl i).toHom)
  refine (connected_iff_exists_forall_reachable (G := H.induce all)).mpr ⟨u 0, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
  exact (path i.castSucc).trans (((hconn i).preconnected ⟨p i.castSucc, left i⟩ ⟨v, hi⟩).map (incl i).toHom)

namespace CylindricalPortion

variable (P : CylindricalPortion G S m t)

theorem core_connected : P.core.Connected := by
  have ht := P.circumference
  let j : Fin t := ⟨0, by omega⟩
  have hc (i : Fin m) : (P.core.spanningCoe.induce (P.layer i).verts).Connected := by
    let f : (P.layer i).coe →g P.core.spanningCoe.induce (P.layer i).verts :=
      ⟨id, fun he => P.edge_of_layer i he⟩
    exact (P.connected i).coe.map f (fun x => ⟨x, rfl⟩)
  have h := connected_chain (H := P.core.spanningCoe) P.length_pos
    (fun i => (P.layer i).verts) (fun i => P.portal i j) hc
    (fun i => P.left_portal i ⟨j, rfl⟩) (fun i => P.right_portal i ⟨j, rfl⟩)
  have he : (⋃ i, (P.layer i).verts) = P.core.verts := by simp [core]
  rw [he] at h
  exact Subgraph.connected_iff'.mpr h

/-- Amalgamating all the layers gives a rooted cycle on the same rail
order. The enlarged merged bags partition the resulting layer. -/
theorem core_covering_cycle [Finite V] :
    ∃ M : MinorModel (railCycle t) P.core.coe,
      (∀ j, ⟨P.portal 0 j, P.portal_subset_core 0 ⟨j, rfl⟩⟩ ∈ M.bag j) ∧
      (∀ j, ⟨P.portal (Fin.last m) j, P.portal_subset_core (Fin.last m) ⟨j, rfl⟩⟩ ∈ M.bag j) ∧
      (⋃ j, M.bag j) = univ := by
  let part (i : Fin m) (j : Fin t) : Set V := Subtype.val '' (P.cycle i).bag j
  have hc (i : Fin m) (j : Fin t) : (P.core.spanningCoe.induce (part i j)).Connected := by
    let f : (P.layer i).coe.induce ((P.cycle i).bag j) →g P.core.spanningCoe.induce (part i j) :=
      ⟨fun x => ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩, fun he => P.edge_of_layer i he⟩
    refine ((P.cycle i).connected j).map f ?_
    rintro ⟨x, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  let M : MinorModel (railCycle t) P.core.spanningCoe := {
    bag := P.cylinderRail
    connected := fun j => connected_chain P.length_pos (fun i => part i j) (fun i => P.portal i j)
      (fun i => hc i j) (fun i => ⟨_, P.cycle_left i j, rfl⟩) (fun i => ⟨_, P.cycle_right i j, rfl⟩)
    disjoint := fun _ _ h => P.cylinderRail_disjoint h
    contact := by
      intro j k h
      let i : Fin m := ⟨0, P.length_pos⟩
      obtain ⟨x, hx, y, hy, he⟩ := (P.cycle i).contact h
      exact ⟨x.val, Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩,
        y.val, Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩, P.edge_of_layer i he⟩ }
  have hinside (j : Fin t) : M.bag j ⊆ P.core.verts := by
    intro x hx
    obtain ⟨i, y, -, rfl⟩ := Set.mem_iUnion.mp hx
    exact P.vertex_of_layer i y.property
  let N : MinorModel (railCycle t) P.core.coe := M.induceHost P.core.verts hinside
  have ht := P.circumference
  let := (show Nonempty (Fin t) from ⟨⟨0, by omega⟩⟩)
  obtain ⟨T, hT, hcover⟩ := N.extend_partition P.core_connected.coe
  exact ⟨T, fun j => hT j (P.portal_mem_cylinderRail 0 j),
    fun j => hT j (P.portal_mem_cylinderRail (Fin.last m) j), hcover⟩

end CylindricalPortion
end Paper2
