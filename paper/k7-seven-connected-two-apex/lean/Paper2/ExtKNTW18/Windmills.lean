module

public import Paper2.ExtKNTW18.CrossReroute
public import Paper2.ExtKNTW18.RuralLift
import Paper2.ExtKNTW18.ConsecutiveCrosses
public import Paper2.ExtLinkages.SocietyTruncation
import GraphMinor.GM09.Section6
import GraphMinor.GM09.Section9
import GraphMinor.GM16.Section6HairGraphs
import GraphMinor.GM16.SeparationLiftDeletion

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type} {S : Society V E}

/-- The hub, bumps, and spokes of a windmill with (m) vanes. -/
def IsWindmill (S : Society V E) {m : ℕ} (x : V)
    (u z v : Fin m → V) (P Q : Fin m → Graph V E) : Prop :=
  x ∈ V(S.G) ∧ S.Ω.IsClockwiseSeq (List.ofFn (fun i => [u i, z i, v i])).flatten ∧
    (∀ i, IsBump S (P i) (u i) (v i) ∧ x ∉ V(P i) ∧ z i ≠ x ∧
      IsGraphPathWithEnds S.G (Q i) x (z i) ∧
      V(Q i) ∩ S.Ω.bar ⊆ {x, z i} ∧ Disjoint V(P i) V(Q i)) ∧
    Pairwise fun i j => Disjoint ((V(P i) ∪ V(Q i)) \ {x}) ((V(P j) ∪ V(Q j)) \ {x})

private theorem cross_after_deleting_hub (hc : S.IsKConnected 5)
    (hnr : ¬ IsNearlyRural S) {x : V} (hx : x ∈ V(S.G)) :
    ∃ P Q, (S.deleteBarVertex x).IsCross P Q := by
  by_contra he
  apply hnr
  apply (nearlyRural_iff_has_cross_transversal hc).mpr
  refine ⟨x, hx, ?_⟩
  intro P Q hc'
  by_contra ha
  exact he ⟨P, Q, isCross_deleteBarVertex_iff.mpr ⟨hc', ha⟩⟩

/-- In a 5-connected society that is not nearly rural, a windmill admits
a clean cross avoiding its hub and all but at most four vanes. -/
theorem windmill_cross_avoiding_most_vanes {m : ℕ} {x : V} {u z v : Fin m → V}
    {P Q : Fin m → Graph V E} (h : IsWindmill S x u z v P Q)
    (hc : S.IsKConnected 5) (hnr : ¬ IsNearlyRural S) :
    ∃ (A B : Graph V E) (a b c d : V) (I : Finset (Fin m)),
      ExtLinkages.IsCleanBoundaryPath S A a c ∧ ExtLinkages.IsCleanBoundaryPath S B b d ∧
      Disjoint V(A) V(B) ∧ S.Ω.Crosses a c b d ∧ x ∉ V(A) ∪ V(B) ∧ I.card ≤ 4 ∧
      ∀ i ∉ I, Disjoint (V(A) ∪ V(B)) (V(P i) ∪ V(Q i)) := by
  classical
  let U := S.deleteBarVertex x
  have hUΩ : U.Ω.bar = S.Ω.bar \ {x} :=
    S.Ω.restrict_bar (sdiff_subset : S.Ω.bar \ {x} ⊆ S.Ω.bar)
  let P' (i : Fin m) := deleteVertices (P i) {x}
  let Q' (i : Fin m) := deleteVertices (Q i) {x}
  let F (i : Fin m) := subgraphUnion U.G (P' i) (Q' i)
  have hP (i : Fin m) : IsGraphPathWithEnds S.G (P i) (u i) (v i) := (h.2.2.1 i).1.1.1
  have hQ (i : Fin m) : IsGraphPathWithEnds S.G (Q i) x (z i) := (h.2.2.1 i).2.2.2.1
  have hP' (i : Fin m) : P' i ≤ U.G := GM16.deleteVertices_mono (hP i).le _
  have hQ' (i : Fin m) : Q' i ≤ U.G := GM16.deleteVertices_mono (hQ i).le _
  have hver (i : Fin m) : V(F i) = (V(P i) ∪ V(Q i)) \ {x} := by
    change V(subgraphUnion U.G (P' i) (Q' i)) = _
    rw [vertexSet_subgraphUnion]
    exact union_sdiff_distrib.symm
  have hdis : Pairwise fun i j => Disjoint V(F i) V(F j) := fun i j hij => by
    change Disjoint V(F i) V(F j)
    rw [hver, hver]
    exact h.2.2.2 hij
  have hroots (i : Fin m) (w : V) (hw : w ∈ V(F i)) :
      ∃ r ∈ U.Ω.bar, Nonempty (GraphWalk (F i) r w) := by
    change w ∈ V(subgraphUnion U.G (P' i) (Q' i)) at hw
    rw [vertexSet_subgraphUnion] at hw
    rcases hw with hw | hw
    · have he : P' i = P i := by
        apply le_antisymm (deleteVertices_le _ _)
        exact ⟨fun _ v => ⟨v, fun he => (h.2.2.1 i).2.1 (he ▸ v)⟩,
          fun _ _ _ hl => (deleteVertices_isLink _ _).mpr ⟨hl,
            fun he => (h.2.2.1 i).2.1 (he ▸ hl.left_mem),
            fun he => (h.2.2.1 i).2.1 (he ▸ hl.right_mem)⟩⟩
      have hb : u i ∈ U.Ω.bar := hUΩ.symm ▸ And.intro (h.2.2.1 i).1.1.2.2.1
        (fun he => (h.2.2.1 i).2.1 (he ▸ (hP i).left_mem))
      have hs : IsGraphConnected (P' i) := he.symm ▸ (hP i).isGraphConnected
      obtain ⟨W⟩ := hs.2 (u i) (he.symm ▸ (hP i).left_mem) w hw
      obtain ⟨W', _⟩ := exists_walk_up_of_le (le_subgraphUnion_left (hP' i) (hQ' i)) W
      exact ⟨u i, hb, ⟨W'⟩⟩
    · have hbar : z i ∈ S.Ω.bar := by
        apply h.2.1.2.1
        exact List.mem_flatten.mpr ⟨[u i, z i, v i], List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩
      have hne := (h.2.2.1 i).2.2.1
      have hz : z i ∈ V(Q' i) := ⟨(hQ i).right_mem, hne⟩
      have hs := GM16.path_delete_endpoint_connected (hQ i).symm hne
      obtain ⟨W⟩ := hs.2 (z i) hz w hw
      obtain ⟨W', _⟩ := exists_walk_up_of_le (le_subgraphUnion_right (hP' i) (hQ' i)) W
      exact ⟨z i, hUΩ.symm ▸ And.intro hbar hne, ⟨W'⟩⟩
  obtain ⟨L, R, a, b, c, d, hL, hR, hLR, hcr, hhits⟩ :=
    exists_cross_meeting_only_pieces_at_feet F
      (fun i => subgraphUnion_le (hP' i) (hQ' i)) hdis hroots (cross_after_deleting_hub hc hnr h.1)
  obtain ⟨⟨hd, p, q, r, s, hL', hR', hcr'⟩, hx⟩ :=
    isCross_deleteBarVertex_iff.mp (show U.IsCross L R from ⟨hLR, a, b, c, d, hL, hR, hcr⟩)
  obtain ⟨A, hAL, B, hBR, a', c', b', d', hA, hB, hAB, hcross⟩ :=
    ExtLinkages.exists_clean_cross_subpaths hL' hR' hd hcr'
  let I := Finset.univ.filter fun i => ((V(L) ∪ V(R)) ∩ V(F i)).Nonempty
  have hI (i : Fin m) : i ∈ I ↔ ((V(L) ∪ V(R)) ∩ V(F i)).Nonempty := by simp [I]
  have select (i : I) : ∃ y : V, y ∈ V(F i) ∧ y ∈ ({a, b, c, d} : Set V) := by
    rcases hhits i ((hI i).mp i.property) with h | h | h | h
    · exact ⟨a, h, Or.inl rfl⟩
    · exact ⟨b, h, Or.inr (Or.inl rfl)⟩
    · exact ⟨c, h, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨d, h, Or.inr (Or.inr (Or.inr rfl))⟩
  choose f hf hfeet using select
  have hinj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (hdis hne) (hf i) (he.symm ▸ hf j)
  have hcard : I.card ≤ 4 := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← ncard_range_of_injective hinj]
    refine (ncard_le_ncard (range_subset_iff.mpr hfeet) (by simp)).trans ?_
    exact (ncard_insert_le _ _).trans (by
      have hb := ncard_insert_le b ({c, d} : Set V)
      have hc := ncard_insert_le c ({d} : Set V)
      rw [ncard_singleton] at hc
      omega)
  have hsub := union_subset_union hAL.vertexSet_mono hBR.vertexSet_mono
  refine ⟨A, B, a', b', c', d', I, hA, hB, hAB, hcross, fun he => hx (hsub he), hcard, ?_⟩
  intro i hi
  apply Set.disjoint_left.mpr
  intro w hw hw'
  apply hi
  apply (hI i).mpr
  refine ⟨w, hsub hw, ?_⟩
  rw [hver]
  exact ⟨hw', fun he => hx (he ▸ hsub hw)⟩

/-- An exterior clean cross and three windmill vanes produce a turtle
when the hub is interior. The middle bump is the neck. -/
theorem hasTurtle_of_windmill_with_clean_cross {m : ℕ} {x : V}
    {u z v : Fin m → V} {P Q : Fin m → Graph V E} (h : IsWindmill S x u z v P Q)
    (hx : x ∉ S.Ω.bar) {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k)
    {A B : Graph V E} {a b c d : V}
    (hA : ExtLinkages.IsCleanBoundaryPath S A a c) (hB : ExtLinkages.IsCleanBoundaryPath S B b d)
    (hAB : Disjoint V(A) V(B))
    (hcross : ∀ r : Fin m, r = i ∨ r = j ∨ r = k →
      Disjoint (V(A) ∪ V(B)) (V(P r) ∪ V(Q r)))
    (hcw : S.Ω.IsClockwiseSeq [z i, u j, z j, v j, z k, a, b, c, d]) : HasTurtle S := by
  have hQ (r : Fin m) : IsGraphPathWithEnds S.G (Q r) x (z r) := (h.2.2.1 r).2.2.2.1
  have clean (r : Fin m) : V(Q r) ∩ S.Ω.bar ⊆ {z r} := by
    rintro w ⟨hwQ, hwbar⟩
    exact ((h.2.2.1 r).2.2.2.2.1 ⟨hwQ, hwbar⟩).resolve_left (fun he => hx (he ▸ hwbar))
  have meet {r : Fin m} (hne : j ≠ r) : V(Q j) ∩ V(Q r) = {x} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (show x ∈ V(Q j) ∩ V(Q r) from
      ⟨(hQ j).left_mem, (hQ r).left_mem⟩))
    rintro w ⟨hwj, hwr⟩
    by_contra hne'
    exact Set.disjoint_left.mp (h.2.2.2 hne) ⟨Or.inr hwj, hne'⟩ ⟨Or.inr hwr, hne'⟩
  have disjoint_bump {r : Fin m} (hne : j ≠ r) : Disjoint V(Q r) V(P j) := by
    apply Set.disjoint_left.mpr
    intro w hwq hwp
    have hwx : w ≠ x := fun he => (h.2.2.1 j).2.1 (he ▸ hwp)
    exact Set.disjoint_left.mp (h.2.2.2 hne) ⟨Or.inl hwp, hwx⟩ ⟨Or.inr hwq, hwx⟩
  let R (r : Fin m) := subgraphUnion S.G (Q j) (Q r)
  have body {r : Fin m} (hne : j ≠ r) (hr : r = i ∨ r = k) :
      IsGraphPathWithEnds S.G (R r) (z j) (z r) ∧
      Disjoint (V(R r) \ {z j, z r}) (V(A) ∪ V(B) ∪ V(P j) ∪ S.Ω.bar) := by
    refine ⟨(hQ j).symm.subgraphUnion (hQ r) (meet hne), ?_⟩
    have hR : V(R r) = V(Q j) ∪ V(Q r) := vertexSet_subgraphUnion S.G _ _
    rw [hR]
    apply Set.disjoint_left.mpr
    rintro w ⟨hwj | hwr, hn⟩ ((hw | hwL) | hwbar)
    · exact Set.disjoint_left.mp (hcross j (Or.inr (Or.inl rfl))) hw (Or.inr hwj)
    · exact Set.disjoint_left.mp (h.2.2.1 j).2.2.2.2.2 hwL hwj
    · exact hn (Or.inl (clean j ⟨hwj, hwbar⟩))
    · exact Set.disjoint_left.mp (hcross r (hr.elim Or.inl (fun he => Or.inr (Or.inr he))))
        hw (Or.inr hwr)
    · exact Set.disjoint_left.mp (disjoint_bump hne) hwr hwL
    · exact hn (Or.inr (clean r ⟨hwr, hwbar⟩))
  have hd := hcross j (Or.inr (Or.inl rfl))
  have hpA : z i ∉ V(A) := fun hp =>
    Set.disjoint_left.mp (hcross i (Or.inl rfl)) (Or.inl hp) (Or.inr (hQ i).right_mem)
  have hrB : z k ∉ V(B) := fun hp =>
    Set.disjoint_left.mp (hcross k (Or.inr (Or.inr rfl))) (Or.inr hp) (Or.inr (hQ k).right_mem)
  obtain ⟨h₀, hd₀⟩ := body hij.symm (Or.inl rfl)
  obtain ⟨h₁, hd₁⟩ := body hjk (Or.inr rfl)
  exact hasTurtle_of_cross_neck_and_body hcw ⟨hA.1, hA.2.subset⟩ ⟨hB.1, hB.2.subset⟩
    (h.2.2.1 j).1 hAB (hd.mono subset_union_left subset_union_left)
    (hd.mono subset_union_right subset_union_left) hpA hrB h₀ h₁ hd₀ hd₁

end Paper2.ExtKNTW18
