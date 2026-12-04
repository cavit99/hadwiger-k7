module

public import Paper2.ExtKNTW18.Fans
public import Paper2.ExtKNTW18.RuralLift
import Paper2.ExtKNTW18.CrossReroute
import GraphMinor.GM16.Section6HairGraphs
import GraphMinor.GM16.PathEndSubpath
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section7
import GraphMinor.GM09.Section10e

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type} {S : Society V E}

private theorem fan_cross_avoiding_most_blades_in {m : ℕ} {x y : V} {u v : Fin m → V}
    {P Q : Fin m → Graph V E} (h : IsFan S x y u v P Q) {U : Society V E}
    (hGU : ((S.deleteBarVertex x).deleteBarVertex y).G ≤ U.G)
    (hΩU : ((S.deleteBarVertex x).deleteBarVertex y).Ω.bar ⊆ U.Ω.bar)
    (hcross : ∃ A B, U.IsCross A B) :
    ∃ (A B : Graph V E) (I : Finset (Fin m)), U.IsCross A B ∧ I.card ≤ 4 ∧
      ∀ i ∉ I, Disjoint (V(A) ∪ V(B)) ((V(P i) ∪ V(Q i)) \ {x, y}) := by
  let D := (S.deleteBarVertex x).deleteBarVertex y
  let P' (i : Fin m) := deleteVertices (P i) {x}
  let Q' (i : Fin m) := deleteVertices (Q i) {y}
  let F (i : Fin m) := subgraphUnion U.G (P' i) (Q' i)
  have hDV : V(D.G) = (V(S.G) \ {x}) \ {y} := rfl
  have hDΩ : D.Ω.bar = (S.Ω.bar \ {x}) \ {y} := by
    have bar (T : Society V E) (w : V) : (T.deleteBarVertex w).Ω.bar = T.Ω.bar \ {w} :=
      T.Ω.restrict_bar sdiff_subset
    dsimp only [D]
    rw [bar, bar]
  have embed {R : Graph V E} {z : V} (hR : R ≤ S.G)
      (hsub : V(deleteVertices R {z}) ⊆ V(S.G) \ ({x, y} : Set V)) :
      deleteVertices R {z} ≤ D.G := by
    refine ⟨fun w hw => hDV.symm ▸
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
  have hP' (i : Fin m) : P' i ≤ U.G := (embed (hP i).le (hPs i)).trans hGU
  have hQ' (i : Fin m) : Q' i ≤ U.G := (embed (hQ i).le (hQs i)).trans hGU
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
    apply And.imp (fun hu => hΩU (hDΩ.symm ▸ hu)) (fun hv => hΩU (hDΩ.symm ▸ hv))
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
  exact ⟨L, R, I, hLR, hI, fun i hi => hVF i ▸ havoids i hi⟩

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
  obtain ⟨L, R, I, hLR, hI, havoids⟩ :=
    fan_cross_avoiding_most_blades_in h le_rfl Subset.rfl hcross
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
  exact ⟨he, Set.disjoint_left.mp hhubs hw⟩

/-- If the fan hubs meet every cross, a cross avoiding the first hub
can be chosen clean through the second hub. Outside that hub it meets
at most four blades. -/
theorem fan_cross_through_second_hub {m : ℕ} {x y : V} {u v : Fin m → V}
    {P Q : Fin m → Graph V E} (h : IsFan S x y u v P Q)
    (hcover : ∀ A B, S.IsCross A B → ((V(A) ∪ V(B)) ∩ ({x, y} : Set V)).Nonempty)
    (hcross : ∃ A B, (S.deleteBarVertex x).IsCross A B) :
    ∃ (A B : Graph V E) (a b c d : V) (I : Finset (Fin m)),
      ExtLinkages.IsCleanBoundaryPath S A a c ∧ ExtLinkages.IsCleanBoundaryPath S B b d ∧
      Disjoint V(A) V(B) ∧ S.Ω.Crosses a c b d ∧ x ∉ V(A) ∪ V(B) ∧
      y ∈ V(A) ∪ V(B) ∧ I.card ≤ 4 ∧
      ∀ i ∉ I, Disjoint ((V(A) ∪ V(B)) \ {y}) (V(P i) ∪ V(Q i)) := by
  let T := S.deleteBarVertex x
  have hs : (T.deleteBarVertex y).Ω.bar ⊆ T.Ω.bar :=
    (T.Ω.restrict_bar sdiff_subset).subset.trans sdiff_subset
  obtain ⟨L, R, I, hLR, hI, havoids⟩ :=
    fan_cross_avoiding_most_blades_in h (deleteVertices_le _ _) hs hcross
  obtain ⟨⟨hdisLR, a, c, b, d, hL, hR, hcr⟩, hx⟩ := isCross_deleteBarVertex_iff.mp hLR
  obtain ⟨A, hAL, B, hBR, a', c', b', d', hA, hB, hAB, hc⟩ :=
    ExtLinkages.exists_clean_cross_subpaths hL hR hdisLR hcr
  have hsub := union_subset_union hAL.vertexSet_mono hBR.vertexSet_mono
  have hx' : x ∉ V(A) ∪ V(B) := fun he => hx (hsub he)
  have hy' : y ∈ V(A) ∪ V(B) := by
    obtain ⟨w, hw, (rfl | rfl)⟩ := hcover A B ⟨hAB, a', c', b', d', hA.1, hB.1, hc⟩
    · exact (hx' hw).elim
    · exact hw
  refine ⟨A, B, a', b', c', d', I, hA, hB, hAB, hc, hx', hy', hI, ?_⟩
  intro i hi
  apply Set.disjoint_left.mpr
  rintro w ⟨hw, hny⟩ hw'
  apply Set.disjoint_left.mp (havoids i hi) (hsub hw)
  exact ⟨hw', fun he => he.elim (fun he => hx' (he ▸ hw)) hny⟩

/-- A cross through the second hub gives a bump and an arm from that
hub to a boundary vertex between the bump ends. The arm is clean even
when the hub is a boundary vertex. -/
theorem fan_jump_arm_through_second_hub {m : ℕ} {x y : V} {u v : Fin m → V}
    {P Q : Fin m → Graph V E} (h : IsFan S x y u v P Q)
    (hcover : ∀ A B, S.IsCross A B → ((V(A) ∪ V(B)) ∩ ({x, y} : Set V)).Nonempty)
    (hcross : ∃ A B, (S.deleteBarVertex x).IsCross A B) :
    ∃ (L R : Graph V E) (a b c : V) (I : Finset (Fin m)),
      S.Ω.IsClockwise3 a b c ∧ IsBump S L a c ∧ IsGraphPathWithEnds S.G R y b ∧ b ≠ y ∧
      V(R) ∩ S.Ω.bar ⊆ {y, b} ∧ Disjoint V(L) V(R) ∧ x ∉ V(L) ∪ V(R) ∧
      I.card ≤ 4 ∧ ∀ i ∉ I, Disjoint (V(L) ∪ (V(R) \ {y})) (V(P i) ∪ V(Q i)) := by
  obtain ⟨A, B, a, b, c, d, I, hA, hB, hAB, hC, hx, hy, hI, havoid⟩ :=
    fan_cross_through_second_hub h hcover hcross
  have extract {A B : Graph V E} {a b c d : V}
      (hA : ExtLinkages.IsCleanBoundaryPath S A a c)
      (hB : ExtLinkages.IsCleanBoundaryPath S B b d)
      (hAB : Disjoint V(A) V(B)) (hC : S.Ω.Crosses a c b d) (hy : y ∈ V(A))
      (hx : x ∉ V(A) ∪ V(B))
      (havoid : ∀ i ∉ I, Disjoint ((V(A) ∪ V(B)) \ {y}) (V(P i) ∪ V(Q i))) :
      ∃ (L R : Graph V E) (a b c : V) (I : Finset (Fin m)),
        S.Ω.IsClockwise3 a b c ∧ IsBump S L a c ∧ IsGraphPathWithEnds S.G R y b ∧ b ≠ y ∧
        V(R) ∩ S.Ω.bar ⊆ {y, b} ∧ Disjoint V(L) V(R) ∧ x ∉ V(L) ∪ V(R) ∧
        I.card ≤ 4 ∧ ∀ i ∉ I, Disjoint (V(L) ∪ (V(R) \ {y})) (V(P i) ∪ V(Q i)) := by
    have finish {p q w : V} (hb : IsBump S B p q) (horder : S.Ω.IsClockwise3 p w q)
        (hw : w ∈ V(A)) (hwy : w ≠ y) :
        ∃ (L R : Graph V E) (a b c : V) (I : Finset (Fin m)),
          S.Ω.IsClockwise3 a b c ∧ IsBump S L a c ∧ IsGraphPathWithEnds S.G R y b ∧ b ≠ y ∧
          V(R) ∩ S.Ω.bar ⊆ {y, b} ∧ Disjoint V(L) V(R) ∧ x ∉ V(L) ∪ V(R) ∧
          I.card ≤ 4 ∧ ∀ i ∉ I, Disjoint (V(L) ∪ (V(R) \ {y})) (V(P i) ∪ V(Q i)) := by
      obtain ⟨R, hRA, _, hR⟩ := hA.1.1.exists_subpath hy hw
      have hRbar : V(R) ∩ S.Ω.bar ⊆ {y, w} := by
        rintro z ⟨hz, hzΩ⟩
        exact GM16.subpath_inter_ends_subset hA.1.1 hR hRA
          ⟨hz, hA.2 ▸ (show z ∈ V(A) ∩ S.Ω.bar from ⟨hRA.vertexSet_mono hz, hzΩ⟩)⟩
      refine ⟨B, R, p, w, q, I, horder, hb, hR, hwy, hRbar, hAB.symm.mono_right hRA.vertexSet_mono,
        fun he => hx (he.elim (fun h => Or.inr h) (fun h => Or.inl (hRA.vertexSet_mono h))), hI, ?_⟩
      intro i hi
      apply (havoid i hi).mono_left
      rintro z (hz | ⟨hz, hzy⟩)
      · exact ⟨Or.inr hz, fun he => Set.disjoint_left.mp hAB (he ▸ hy) hz⟩
      · exact ⟨Or.inl (hRA.vertexSet_mono hz), hzy⟩
    have hB' : IsBump S B b d := ⟨hB.1, hB.2.subset⟩
    have hBreversed : IsBump S B d b :=
      ⟨Society.IsOmegaPathWithEnds.symm S hB.1, hB.2.subset.trans (pair_comm _ _).subset⟩
    rcases hC with hC | hC
    · by_cases hya : a = y
      · exact finish hB' (hC.sublist (by simp))
          hA.1.1.right_mem (hya ▸ hA.1.2.1.symm)
      · have H : S.Ω.IsClockwiseSeq ([a, b, c] ++ [d]) := hC
        exact finish hBreversed (H.append_comm.sublist (by simp)) hA.1.1.left_mem hya
    · by_cases hya : a = y
      · exact finish hBreversed (hC.sublist (by simp))
          hA.1.1.right_mem (hya ▸ hA.1.2.1.symm)
      · have H : S.Ω.IsClockwiseSeq ([d, c] ++ [b, a]) := hC
        exact finish hB' (H.append_comm.sublist (by simp)) hA.1.1.left_mem hya
  rcases hy with hy | hy
  · exact extract hA hB hAB hC hy hx havoid
  · rw [union_comm V(A) V(B)] at hx havoid
    exact extract hB hA hAB.symm (CyclicPerm.Crosses.symm S.Ω hC) hy hx havoid

end Paper2.ExtKNTW18
