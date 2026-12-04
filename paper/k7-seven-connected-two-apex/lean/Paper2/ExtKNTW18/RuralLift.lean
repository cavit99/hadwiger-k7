module

public import Paper2.ExtKNTW18.Truncations
import Paper2.ExtLinkages.NestedSocieties
import GraphMinor.GM09.DiscDrawing
public import GraphMinor.GM09.Section6b
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section2e
import GraphMinor.GM16.SeparationLift

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor GraphMinor.GM09

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

private theorem isRestriction_deleteBarVertex (S : Society V E) (v : V) :
    S.Ω.IsRestriction ({v}ᶜ : Set V) (S.deleteBarVertex v).Ω := by
  obtain ⟨_, hstep⟩ := S.Ω.isRestriction_restrict
    (sdiff_subset : S.Ω.bar \ {v} ⊆ S.Ω.bar)
  exact ⟨S.Ω.restrict_bar sdiff_subset, hstep⟩

private theorem rural_of_same_boundary {A B : Society V E}
    (hG : A.G ≤ B.G) (hbar : A.Ω.bar = B.Ω.bar)
    (hclock : ∀ a b c, A.Ω.IsClockwise3 a b c → B.Ω.IsClockwise3 a b c)
    (hr : B.IsRuralSociety) : A.IsRuralSociety := by
  obtain ⟨I, hI, he, hr⟩ := hr
  have hI' : I.bar ⊆ V(A.G) := he.symm ▸ empty_subset _
  let M : Neighborhood V E := ⟨A.G, A.Ω, I, A.finite_V, A.finite_E, A.bar_subset, hI'⟩
  refine ⟨I, hI', he, hr.ofSubgraph (N' := M) hG ?_ hclock ?_ (fun _ _ _ h => h)⟩
  · exact hbar.trans (inter_eq_left.mpr (hbar ▸ A.bar_subset)).symm
  · exact (inter_eq_left.mpr hI').symm

/-- The nearly rural outcome is equivalent to rurality of a canonical
single-vertex deletion of the society. -/
theorem nearlyRural_iff_deleteBarVertex :
    IsNearlyRural S ↔ ∃ v ∈ V(S.G), (S.deleteBarVertex v).IsRuralSociety := by
  constructor
  · rintro ⟨v, hv, A, hG, hA, hr⟩
    have hD := isRestriction_deleteBarVertex S v
    have hbar := hD.1.trans hA.1.symm
    refine ⟨v, hv, rural_of_same_boundary (le_of_eq hG.symm) hbar ?_ hr⟩
    intro a b c h
    obtain ⟨ha, hb, hc, habc⟩ := hD.isClockwise3_iff.mp h
    exact hA.isClockwise3_iff.mpr ⟨hbar ▸ ha, hbar ▸ hb, hbar ▸ hc, habc⟩
  · rintro ⟨v, hv, hr⟩
    exact ⟨v, hv, S.deleteBarVertex v, rfl, isRestriction_deleteBarVertex S v, hr⟩

/-- Near-rurality of a rural truncation lifts through the same deletion. -/
theorem nearlyRural_of_nearlyRural_core (hc : S.IsKConnected 5)
    (ht : S.IsComposition U N) (hr : N.IsRural) (hU : IsNearlyRural U) :
    IsNearlyRural S := by
  obtain ⟨v, hv, hrv⟩ := nearlyRural_iff_deleteBarVertex.mp hU
  exact nearlyRural_iff_deleteBarVertex.mpr
    ⟨v, ht.1.1.1.vertexSet_mono hv, ExtLinkages.rural_delete_of_rural_core_delete hc ht hr v hrv⟩

/-- Deleting one vertex costs at most one in the connectivity of a society. -/
theorem connected_after_deleting_vertex {k : ℕ} {v : V} (hv : v ∈ V(S.G))
    (hc : S.IsKConnected (k + 1)) : (S.deleteBarVertex v).IsKConnected k := by
  intro j hj A B hsep
  have hvG : ({v} : Set V) ⊆ V(S.G) := singleton_subset_iff.mpr hv
  obtain ⟨hLift, horder⟩ := GM16.liftLocationPair_isSeparation (p := (A, B)) hvG hsep.1.1
  apply hc (j + 1) (by omega) _ _
  refine ⟨⟨hLift, ?_⟩, ?_, ?_⟩
  · show S.Ω.bar ⊆ V(B) ∪ {v}
    intro x hx
    by_cases h : x = v
    · exact Or.inr h
    · apply Or.inl
      apply hsep.1.2
      rw [(isRestriction_deleteBarVertex S v).1]
      exact ⟨hx, h⟩
  · rw [horder]
    have hmono := ncard_union_le ({v} : Set V) (V(A) ∩ V(B))
    have hj' := hsep.2.1
    simp only [ncard_singleton] at hmono
    exact hmono.trans (by omega)
  · intro he
    apply hsep.2.2
    apply hsep.1.1.2.1.vertexSet_mono.antisymm
    rintro x ⟨hx, hxv⟩
    change V(B) ∪ {v} = V(S.G) at he
    exact (show x ∈ V(B) ∪ {v} from he.symm ▸ hx).resolve_right hxv

private theorem path_le_delete_singleton {P : Graph V E} (hle : P ≤ S.G) {v : V}
    (hv : v ∉ V(P)) : P ≤ (S.deleteBarVertex v).G := by
  change P ≤ deleteVertices S.G {v}
  have havoid {x : V} (hx : x ∈ V(P)) : x ∉ ({v} : Set V) := by
    rintro rfl
    exact hv hx
  exact ⟨fun _ hx => ⟨hle.vertexSet_mono hx, havoid hx⟩,
    fun _ _ _ h => (deleteVertices_isLink S.G {v}).mpr
      ⟨h.mono hle, havoid h.left_mem, havoid h.right_mem⟩⟩

/-- A cross survives the deletion of a vertex exactly when it avoids the vertex. -/
theorem isCross_deleteBarVertex_iff {v : V} {P Q : Graph V E} :
    (S.deleteBarVertex v).IsCross P Q ↔ S.IsCross P Q ∧ v ∉ V(P) ∪ V(Q) := by
  have hR := isRestriction_deleteBarVertex S v
  have hle := deleteVertices_le S.G ({v} : Set V)
  constructor
  · rintro ⟨hd, a, b, c, d, hP, hQ, hcross⟩
    obtain ⟨ha, hb, hc, hd', hor⟩ := hR.crosses_iff.mp hcross
    refine ⟨⟨hd, a, b, c, d, ⟨hP.1.mono hle, hP.2.1, hR.bar_subset ha, hR.bar_subset hb⟩,
      ⟨hQ.1.mono hle, hQ.2.1, hR.bar_subset hc, hR.bar_subset hd'⟩, hor⟩, ?_⟩
    rintro (hv | hv)
    · exact (hP.1.le.vertexSet_mono hv).2 rfl
    · exact (hQ.1.le.vertexSet_mono hv).2 rfl
  · rintro ⟨⟨hd, a, b, c, d, hP, hQ, hcross⟩, hv⟩
    have hp := path_le_delete_singleton hP.1.le (fun he => hv (Or.inl he))
    have hq := path_le_delete_singleton hQ.1.le (fun he => hv (Or.inr he))
    have mem_bar {R : Graph V E} {x : V} (hx : x ∈ V(R)) (hxbar : x ∈ S.Ω.bar)
        (hRv : v ∉ V(R)) : x ∈ (S.deleteBarVertex v).Ω.bar := by
      rw [hR.1]
      exact ⟨hxbar, fun he => hRv (he ▸ hx)⟩
    have ha := mem_bar hP.1.left_mem hP.2.2.1 (fun he => hv (Or.inl he))
    have hb := mem_bar hP.1.right_mem hP.2.2.2 (fun he => hv (Or.inl he))
    have hc := mem_bar hQ.1.left_mem hQ.2.2.1 (fun he => hv (Or.inr he))
    have hd' := mem_bar hQ.1.right_mem hQ.2.2.2 (fun he => hv (Or.inr he))
    refine ⟨hd, a, b, c, d, ⟨?_, hP.2.1, ha, hb⟩, ⟨?_, hQ.2.1, hc, hd'⟩,
      hR.crosses_iff.mpr ⟨ha, hb, hc, hd', hcross⟩⟩
    · exact ⟨hp, hP.1.2⟩
    · exact ⟨hq, hQ.1.2⟩

/-- A cross-free 4-connected society is rural. -/
theorem rural_of_no_cross (hc : S.IsKConnected 4)
    (hcross : ¬ ∃ P Q : Graph V E, S.IsCross P Q) : S.IsRuralSociety := by
  apply S.theorem_2_4_proof (fun j hj => hc j (by omega)) hcross
  rintro ⟨P, Q, T, htripod⟩
  obtain ⟨L, R, hsep, _⟩ := (theorem_2_3_proof S htripod).resolve_left hcross
  exact hc 3 (by decide) L R hsep.1

/-- In a 5-connected society, a vertex that meets every cross is precisely
a vertex whose deletion gives a rural society. -/
theorem rural_deleteBarVertex_iff_hits_crosses (hc : S.IsKConnected 5)
    {v : V} (hv : v ∈ V(S.G)) :
    (S.deleteBarVertex v).IsRuralSociety ↔ ∀ P Q, S.IsCross P Q → v ∈ V(P) ∪ V(Q) := by
  constructor
  · rintro ⟨I, hI, _, hr⟩ P Q h
    by_contra hv'
    exact not_omegaPathsCross_of_isRural hr (isCross_deleteBarVertex_iff.mpr ⟨h, hv'⟩)
  · intro h
    let A := S.deleteBarVertex v
    have hconn : A.IsKConnected 4 := connected_after_deleting_vertex hv hc
    have hcross : ¬ ∃ P Q : Graph V E, A.IsCross P Q := by
      rintro ⟨P, Q, hPQ⟩
      obtain ⟨hPQ, hv'⟩ := isCross_deleteBarVertex_iff.mp hPQ
      exact hv' (h P Q hPQ)
    exact rural_of_no_cross hconn hcross

/-- Near-rurality of a 5-connected society is equivalent to a one-vertex
transversal of its crosses. -/
theorem nearlyRural_iff_has_cross_transversal (hc : S.IsKConnected 5) :
    IsNearlyRural S ↔ ∃ v ∈ V(S.G), ∀ P Q, S.IsCross P Q → v ∈ V(P) ∪ V(Q) :=
  nearlyRural_iff_deleteBarVertex.trans
    ⟨fun ⟨v, hv, hr⟩ => ⟨v, hv, (rural_deleteBarVertex_iff_hits_crosses hc hv).mp hr⟩,
     fun ⟨v, hv, h⟩ => ⟨v, hv, (rural_deleteBarVertex_iff_hits_crosses hc hv).mpr h⟩⟩

/-- In the fan case of KNTW Lemma 9.2, deleting the two hubs gives a rural
society exactly when their pair meets every cross. -/
theorem rural_delete_two_iff_hits_crosses (hc : S.IsKConnected 6)
    {x y : V} (hx : x ∈ V(S.G)) (hy : y ∈ V(S.G)) (hne : x ≠ y) :
    ((S.deleteBarVertex x).deleteBarVertex y).IsRuralSociety ↔
      ∀ P Q, S.IsCross P Q → ((V(P) ∪ V(Q)) ∩ ({x, y} : Set V)).Nonempty := by
  let T := (S.deleteBarVertex x).deleteBarVertex y
  have hy' : y ∈ V((S.deleteBarVertex x).G) := ⟨hy, hne.symm⟩
  have hconn : T.IsKConnected 4 :=
    connected_after_deleting_vertex hy' (connected_after_deleting_vertex hx hc)
  have iff_cross {P Q : Graph V E} :
      T.IsCross P Q ↔ S.IsCross P Q ∧ x ∉ V(P) ∪ V(Q) ∧ y ∉ V(P) ∪ V(Q) := by
    dsimp only [T]
    rw [isCross_deleteBarVertex_iff, isCross_deleteBarVertex_iff]
    exact and_assoc
  constructor
  · rintro ⟨I, hI, _, hr⟩ P Q hp
    by_contra havoid
    have hx' : x ∉ V(P) ∪ V(Q) := fun h => havoid ⟨x, h, Or.inl rfl⟩
    have hy' : y ∉ V(P) ∪ V(Q) := fun h => havoid ⟨y, h, Or.inr rfl⟩
    exact not_omegaPathsCross_of_isRural hr (iff_cross.mpr ⟨hp, hx', hy'⟩)
  · intro hhit
    apply rural_of_no_cross hconn
    rintro ⟨P, Q, hPQ⟩
    obtain ⟨hPQ, hx', hy'⟩ := iff_cross.mp hPQ
    obtain ⟨z, hz, rfl | rfl⟩ := hhit P Q hPQ
    · exact hx' hz
    · exact hy' hz

end Paper2.ExtKNTW18
