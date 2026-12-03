module

public import Paper2.HighTangle.Fans
public import Paper2.HandoffLifting
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V W : Type} {H : SimpleGraph V} {G : SimpleGraph W}

private theorem connected_liftSet (M : MinorModel H G) {S : Set V} (hS : (H.induce S).Connected) :
    (G.induce (M.liftSet S)).Connected := by
  let N : MinorModel (clique 1) H :=
    { bag := fun _ => S
      connected := fun _ => hS
      disjoint := fun i j h => (h (Subsingleton.elim i j)).elim
      contact := by intro i j h; exact (h.ne (Subsingleton.elim i j)).elim }
  exact (N.comp M).connected 0

/-- Lift a fan through a minor model, keeping an anchored singleton centre
and the chosen endpoint anchors. Each arm uses only its allotted bags. -/
theorem lift_fan_at_anchor (M : MinorModel H G) {x : V} {r : W} {Y : Set V} {Z : Set W}
    {d : ℕ} (P : Fan H x Y d) (hr : M.bag x = {r})
    (hZ : ∀ y ∈ Y, ∃ w ∈ M.bag y, w ∈ Z) :
    ∃ Q : Fan G r Z d, ∀ i, {w | w ∈ (Q.walk i).support} ⊆
      M.liftSet {v | v ∈ (P.walk i).support} := by
  classical
  let S (i : Fin d) : Set V := {v | v ∈ (P.walk i).support}
  let T (i : Fin d) := M.liftSet (S i)
  have hT (i : Fin d) : (G.induce (T i)).Connected :=
    connected_liftSet M (P.walk i).connected_induce_support
  have hrbag : r ∈ M.bag x := hr.symm ▸ mem_singleton r
  have hrT (i : Fin d) : r ∉ T i := by
    rintro ⟨v, hvi, hv⟩
    have hne : x ≠ v := fun he => P.center_avoided i (he ▸ hvi)
    exact Set.disjoint_left.1 (M.disjoint hne) hrbag hv
  have hd : Pairwise fun i j => Disjoint (T i) (T j) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro w ⟨v, hv, hw⟩ ⟨v', hv', hw'⟩
    by_cases h : v = v'
    · exact Set.disjoint_left.1 (P.disjoint hij) hv (h ▸ hv')
    · exact Set.disjoint_left.1 (M.disjoint h) hw hw'
  have step (i : Fin d) :
      ∃ (v w : W) (q : G.Walk v w), G.Adj r v ∧ w ∈ Z ∧ q.IsPath ∧
        ∀ u ∈ q.support, u ∈ T i := by
    obtain ⟨r', hr', v, hv, hrv⟩ := M.contact (P.edge i)
    have he : r' = r := by simpa only [hr, mem_singleton_iff] using hr'
    obtain ⟨w, hw, hwz⟩ := hZ (P.last i) (P.last_mem i)
    have hvT : v ∈ T i := ⟨P.first i, (P.walk i).start_mem_support, hv⟩
    have hwT : w ∈ T i := ⟨P.last i, (P.walk i).end_mem_support, hw⟩
    obtain ⟨q⟩ := (hT i).preconnected ⟨v, hvT⟩ ⟨w, hwT⟩
    let f : G.induce (T i) →g G := ⟨Subtype.val, fun hadj => hadj⟩
    refine ⟨v, w, q.toPath.val.map f, he ▸ hrv, hwz, q.toPath.property.map Subtype.val_injective, ?_⟩
    intro u hu
    rw [Walk.support_map] at hu
    obtain ⟨u', _, h⟩ := List.mem_map.1 hu
    exact h ▸ u'.2
  choose v w q hrv hw hq hsupport using step
  let Q : Fan G r Z d :=
    { first := v
      last := w
      edge := hrv
      walk := q
      isPath := hq
      last_mem := hw
      center_avoided := fun i h => hrT i (hsupport i _ h)
      disjoint := fun _ _ hij => (hd hij).mono (fun _ h => hsupport _ _ h) (fun _ h => hsupport _ _ h) }
  exact ⟨Q, fun i _ h => hsupport i _ h⟩

end Paper2.HighTangle
