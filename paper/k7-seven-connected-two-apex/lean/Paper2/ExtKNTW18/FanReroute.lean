module

public import Paper2.ExtKNTW18.Fans
public import Paper2.ExtKNTW18.RuralLift
import Paper2.ExtKNTW18.CrossReroute
import GraphMinor.GM16.Section6HairGraphs

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type} {S : Society V E}

/-- If a cross avoids the two hubs, one can choose a clean cross
that avoids them and at most four blades need to be discarded. -/
theorem fan_cross_avoiding_most_blades {m : ℕ} {x y : V} {u v : Fin m → V}
    {P Q : Fin m → Graph V E} (h : IsFan S x y u v P Q)
    (hcross : ∃ A B, ((S.deleteBarVertex x).deleteBarVertex y).IsCross A B) :
    ∃ (A B : Graph V E) (a b c d : V) (I : Finset (Fin m)),
      ExtLinkages.IsCleanBoundaryPath S A a c ∧ ExtLinkages.IsCleanBoundaryPath S B b d ∧
      Disjoint V(A) V(B) ∧ S.Ω.Crosses a c b d ∧
      Disjoint (V(A) ∪ V(B)) {x, y} ∧ I.card ≤ 4 ∧
      ∀ i ∉ I, Disjoint (V(A) ∪ V(B)) (V(P i) ∪ V(Q i)) := by
  let U := (S.deleteBarVertex x).deleteBarVertex y
  let P' (i : Fin m) := deleteVertices (P i) {x}
  let Q' (i : Fin m) := deleteVertices (Q i) {y}
  let F (i : Fin m) := subgraphUnion U.G (P' i) (Q' i)
  have hUV : V(U.G) = (V(S.G) \ {x}) \ {y} := rfl
  have hUΩ : U.Ω.bar = (S.Ω.bar \ {x}) \ {y} := by
    have bar (T : Society V E) (w : V) : (T.deleteBarVertex w).Ω.bar = T.Ω.bar \ {w} :=
      T.Ω.restrict_bar sdiff_subset
    dsimp only [U]
    rw [bar, bar]
  have embed {R : Graph V E} {z : V} (hR : R ≤ S.G)
      (hsub : V(deleteVertices R {z}) ⊆ V(S.G) \ ({x, y} : Set V)) :
      deleteVertices R {z} ≤ U.G := by
    refine ⟨fun w hw => hUV.symm ▸
      ⟨⟨(hsub hw).1, fun he => (hsub hw).2 (Or.inl he)⟩, fun he => (hsub hw).2 (Or.inr he)⟩, ?_⟩
    intro e p q hpq
    have hL := (deleteVertices_isLink R {z}).mp hpq
    change (deleteVertices (deleteVertices S.G {x}) {y}).IsLink e p q
    apply (deleteVertices_isLink _ _).mpr
    refine ⟨(deleteVertices_isLink _ _).mpr ⟨hL.1.mono hR,
        fun he => (hsub hpq.left_mem).2 (Or.inl he),
        fun he => (hsub hpq.right_mem).2 (Or.inl he)⟩,
      fun he => (hsub hpq.left_mem).2 (Or.inr he),
      fun he => (hsub hpq.right_mem).2 (Or.inr he)⟩
  have hP (i : Fin m) := (h.2.2.1 i).1
  have hQ (i : Fin m) := (h.2.2.1 i).2.1
  have hPs (i : Fin m) := (h.2.2.1 i).2.2.1
  have hQs (i : Fin m) := (h.2.2.1 i).2.2.2.1
  have hP' (i : Fin m) : P' i ≤ U.G := embed (hP i).le (hPs i)
  have hQ' (i : Fin m) : Q' i ≤ U.G := embed (hQ i).le (hQs i)
  have hVF (i : Fin m) : V(F i) = (V(P i) ∪ V(Q i)) \ {x, y} := by
    change V(subgraphUnion U.G (P' i) (Q' i)) = _
    rw [vertexSet_subgraphUnion]
    ext w
    change (w ∈ V(P i) \ {x} ∨ w ∈ V(Q i) \ {y}) ↔ _
    refine ⟨?_, ?_⟩
    · rintro (hw | hw)
      · exact ⟨Or.inl hw.1, (hPs i hw).2⟩
      · exact ⟨Or.inr hw.1, (hQs i hw).2⟩
    · rintro ⟨hw | hw, hn⟩
      · exact Or.inl ⟨hw, fun he => hn (Or.inl he)⟩
      · exact Or.inr ⟨hw, fun he => hn (Or.inr he)⟩
  have hdis : Pairwise fun i j => Disjoint V(F i) V(F j) := by
    intro i j hij
    rw [hVF, hVF]
    exact h.2.2.2 hij
  have hbars (i : Fin m) : u i ∈ U.Ω.bar ∧ v i ∈ U.Ω.bar := by
    have hu := (h.2.1 u (fun _ => Or.inl rfl)).2.1 (u i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hv := (h.2.1 v (fun _ => Or.inr rfl)).2.1 (v i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hn := (h.2.2.1 i).2.2.2.2.2.2
    rw [hUΩ]
    exact ⟨⟨⟨hu, fun he => hn.1 (Or.inl he)⟩, fun he => hn.1 (Or.inr he)⟩,
      ⟨⟨hv, fun he => hn.2 (Or.inl he)⟩, fun he => hn.2 (Or.inr he)⟩⟩
  have roots (i : Fin m) (w : V) (hw : w ∈ V(F i)) :
      ∃ b ∈ U.Ω.bar, Nonempty (GraphWalk (F i) b w) := by
    have arm {R : Graph V E} {a b : V} (hR : IsGraphPathWithEnds S.G R a b) (hne : b ≠ a)
        (hb : b ∈ U.Ω.bar) (hle : deleteVertices R {a} ≤ F i) (hw : w ∈ V(deleteVertices R {a})) :
        ∃ b ∈ U.Ω.bar, Nonempty (GraphWalk (F i) b w) := by
      obtain ⟨W⟩ := (GM16.path_delete_endpoint_connected hR.symm hne).2 b
        ⟨hR.right_mem, hne⟩ w hw
      obtain ⟨W', _⟩ := exists_walk_up_of_le hle W
      exact ⟨b, hb, ⟨W'⟩⟩
    change w ∈ V(subgraphUnion U.G (P' i) (Q' i)) at hw
    rw [vertexSet_subgraphUnion] at hw
    have hn := (h.2.2.1 i).2.2.2.2.2.2
    rcases hw with hw | hw
    · exact arm (hP i) (fun he => hn.1 (Or.inl he))
        (hbars i).1 (le_subgraphUnion_left (hP' i) (hQ' i)) hw
    · exact arm (hQ i) (fun he => hn.2 (Or.inr he))
        (hbars i).2 (le_subgraphUnion_right (hP' i) (hQ' i)) hw
  obtain ⟨L, R, I, hLR, hI, havoids⟩ :=
    exists_cross_avoiding_most_pieces F (fun i => subgraphUnion_le (hP' i) (hQ' i))
      hdis roots hcross
  obtain ⟨hLR', hy⟩ := isCross_deleteBarVertex_iff.mp hLR
  obtain ⟨⟨hdisLR, a, c, b, d, hL, hR, hcr⟩, hx⟩ := isCross_deleteBarVertex_iff.mp hLR'
  obtain ⟨A, hAL, B, hBR, a', c', b', d', hA, hB, hAB, hc⟩ :=
    ExtLinkages.exists_clean_cross_subpaths hL hR hdisLR hcr
  have hsub := union_subset_union hAL.vertexSet_mono hBR.vertexSet_mono
  have hhubs : Disjoint (V(A) ∪ V(B)) ({x, y} : Set V) := by
    apply Set.disjoint_left.mpr
    rintro w hw (rfl | rfl)
    · exact hx (hsub hw)
    · exact hy (hsub hw)
  refine ⟨A, B, a', b', c', d', I, hA, hB, hAB, hc, hhubs, hI, ?_⟩
  intro i hi
  apply Set.disjoint_left.mpr
  intro w hw he
  apply Set.disjoint_left.mp (havoids i hi) (hsub hw)
  rw [hVF]
  exact ⟨he, Set.disjoint_left.mp hhubs hw⟩

end Paper2.ExtKNTW18
