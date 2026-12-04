module

public import Paper2.ExtNT2016.BridgeRegions
import Paper2.Join

/-! Escape paths after deleting the three feet of a local triad,
as used in the proof of Norin–Thomas (9.8)(3). -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} [Finite V]

private theorem connected_of_positive_connectivity {k : ℕ} (hk : 0 < k)
    (h : IsKConnected k G) : G.Connected := by
  have hV : Nonempty V := by
    by_contra hn
    let : IsEmpty V := not_nonempty_iff.mp hn
    exact Nat.not_lt_zero k (by simpa [Paper2.order] using h.1)
  obtain ⟨v⟩ := hV
  apply (connected_iff_exists_forall_reachable G).mpr
  refine ⟨v, fun w => ?_⟩
  by_contra hw
  let A := {x | G.Reachable v x}
  let B := Aᶜ
  have hAB : Disjoint A B := disjoint_compl_right
  have hn := h.2 A B ⟨v, Reachable.rfl⟩ ⟨w, hw⟩ hAB
    (fun x hx y hy he => hy (hx.trans he.reachable))
  exact (Nat.not_le_of_gt hk) (by simpa [B] using hn)

/-- Delete a set smaller than the connectivity and join two surviving
shores by a path whose internal vertices avoid both shores. -/
theorem exists_short_cut_connector {k : ℕ} (hG : IsKConnected k G)
    {T A B : Set V} (hT : T.ncard < k) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAT : A ⊆ Tᶜ) (hBT : B ⊆ Tᶜ) :
    ∃ u ∈ A, ∃ v ∈ B, ∃ p : G.Walk u v, p.IsPath ∧
      (∀ x ∈ p.support, x ∉ T) ∧
      ∀ x ∈ p.support, x ≠ u → x ≠ v → x ∉ A ∪ B := by
  classical
  let H := delete G T
  let f : H →g G := ⟨Subtype.val, fun h => h⟩
  have hconn : H.Connected :=
    connected_of_positive_connectivity (Nat.sub_pos_of_lt hT) (hG.delete hT.le)
  let P (n : ℕ) := ∃ (u v : ↥(Tᶜ)), u.val ∈ A ∧ v.val ∈ B ∧
    ∃ p : H.Walk u v, p.IsPath ∧ p.length = n
  have hex : ∃ n, P n := by
    obtain ⟨u, hu⟩ := hA
    obtain ⟨v, hv⟩ := hB
    obtain ⟨q⟩ := hconn.preconnected ⟨u, hAT hu⟩ ⟨v, hBT hv⟩
    exact ⟨q.toPath.val.length, ⟨u, hAT hu⟩, ⟨v, hBT hv⟩, hu, hv,
      q.toPath.val, q.toPath.property, rfl⟩
  obtain ⟨u, v, hu, hv, p, hp, hn⟩ := Nat.find_spec hex
  let q : G.Walk u.val v.val := p.map f
  have hqs : q.support = p.support.map Subtype.val := by
    change (p.map f).support = p.support.map f
    exact p.support_map f
  refine ⟨u.val, hu, v.val, hv, q, hp.map Subtype.val_injective, ?_, ?_⟩
  · intro x hx
    rw [hqs] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property
  · intro x hx hxu hxv hAB'
    rw [hqs] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    have h0 : j ≠ 0 := by
      rintro rfl
      exact hxu (congrArg Subtype.val (hj.symm.trans p.getVert_zero))
    have hL : j ≠ p.length := by
      rintro rfl
      exact hxv (congrArg Subtype.val (hj.symm.trans p.getVert_length))
    rcases hAB' with ha | hb
    · have hs : P (p.drop j).length :=
        ⟨p.getVert j, v, hj.symm ▸ ha, hv, p.drop j, hp.drop j, rfl⟩
      have hmin := Nat.find_min' hex hs
      rw [← hn, Walk.drop_length] at hmin
      omega
    · have hs : P (p.take j).length :=
        ⟨u, p.getVert j, hu, hj.symm ▸ hb, p.take j, hp.take j, rfl⟩
      have hmin := Nat.find_min' hex hs
      rw [← hn, Walk.take_length, min_eq_left hjle] at hmin
      omega

end Paper2.ExtNT2016
