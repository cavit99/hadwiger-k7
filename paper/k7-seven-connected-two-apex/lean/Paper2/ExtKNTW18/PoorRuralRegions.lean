module

public import Paper2.ExtKNTW18.RegionConnectivity
public import Paper2.ExtKNTW18.PoorRuralTruncations
import Paper2.ExtKNTW18.PoorRuralWindmills
import Paper2.ExtKNTW18.PoorRuralCaps
import Paper2.ExtKNTW18.PoorRuralBoundaryPeeling
import Paper2.ExtKNTW18.BoundaryLoops
import Paper2.ExtKNTW18.RuralBoundaryEuler
import Paper2.ExtKNTW18.Depth
import Paper2.ExtKNTW18.IntervalSelection
import Paper2.ExtKNTW18.RuralLift
import Paper2.ExtKNTW18.WindmillPlacement
import Paper2.ExtLinkages.SocietyTruncation
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section2e
import GraphMinor.GM13.Section7Induced
import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type} {S T : Society V E}

/-- When deleting the first boundary vertex eliminates all crosses, a
cross gives a spoke whose foot lies strictly between the ends of a
disjoint bump in the linear enumeration starting at that vertex. -/
theorem bracketed_spoke_of_cross_at_boundary_cut {n : ℕ} {t : Fin (n + 1) → V}
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = S.Ω.bar)
    (hnc : ¬ ∃ P Q, (S.deleteBarVertex (t 0)).IsCross P Q)
    (hcross : ∃ P Q, S.IsCross P Q) :
    ∃ (a c b : Fin (n + 1)) (P Q : Graph V E),
      a < c ∧ c < b ∧ IsBump S P (t a) (t b) ∧
      IsGraphPathWithEnds S.G Q (t 0) (t c) ∧
      V(Q) ∩ S.Ω.bar ⊆ {t 0, t c} ∧ Disjoint V(P) V(Q) := by
  obtain ⟨P, Q, hpq, u, v, w, y, hp, hq, horder⟩ := hcross
  obtain ⟨P', _, Q', _, u', v', w', y', hp', hq', hd, ho⟩ :=
    ExtLinkages.exists_clean_cross_subpaths hp hq hpq horder
  have hz : t 0 ∈ V(P') ∪ V(Q') := by
    by_contra hz
    exact hnc ⟨P', Q', isCross_deleteBarVertex_iff.mpr
      ⟨⟨hd, u', v', w', y', hp'.1, hq'.1, ho⟩, hz⟩⟩
  have finish {a c b : V} {P Q : Graph V E}
      (ho : S.Ω.IsClockwiseSeq [t 0, a, c, b])
      (hp : IsBump S P a b) (hq : IsGraphPathWithEnds S.G Q (t 0) c)
      (hqbar : V(Q) ∩ S.Ω.bar ⊆ {t 0, c}) (hd : Disjoint V(P) V(Q)) :
      ∃ (a c b : Fin (n + 1)) (P Q : Graph V E),
        a < c ∧ c < b ∧ IsBump S P (t a) (t b) ∧
        IsGraphPathWithEnds S.G Q (t 0) (t c) ∧
        V(Q) ∩ S.Ω.bar ⊆ {t 0, t c} ∧ Disjoint V(P) V(Q) := by
    obtain ⟨i, rfl⟩ := hbar.symm ▸ hp.1.2.2.1
    obtain ⟨j, rfl⟩ := hbar.symm ▸ ho.2.1 c (by simp)
    obtain ⟨k, rfl⟩ := hbar.symm ▸ hp.1.2.2.2
    exact ⟨i, j, k, P, Q, zero_index_clockwise_lt ht (ho.sublist (by simp)),
      zero_index_clockwise_lt ht (ho.sublist (by simp)), hp, hq, hqbar, hd⟩
  have symmBump {P : Graph V E} {a b : V} (hp : IsBump S P a b) : IsBump S P b a :=
    ⟨Society.IsOmegaPathWithEnds.symm S hp.1, hp.2.trans (pair_comm _ _).subset⟩
  have extract {a b c d : V} {P Q : Graph V E}
      (hp : ExtLinkages.IsCleanBoundaryPath S P a b)
      (hq : ExtLinkages.IsCleanBoundaryPath S Q c d)
      (hd : Disjoint V(P) V(Q)) (ho : S.Ω.Crosses a b c d) (hz : t 0 ∈ V(P)) :
      ∃ (a c b : Fin (n + 1)) (P Q : Graph V E),
        a < c ∧ c < b ∧ IsBump S P (t a) (t b) ∧
        IsGraphPathWithEnds S.G Q (t 0) (t c) ∧
        V(Q) ∩ S.Ω.bar ⊆ {t 0, t c} ∧ Disjoint V(P) V(Q) := by
    have hpZ : t 0 ∈ ({a, b} : Set V) := hp.2 ▸ ⟨hz, hbar ▸ mem_range_self 0⟩
    have hbump : IsBump S Q c d := ⟨hq.1, hq.2.subset⟩
    rcases hpZ with he | he
    · change t 0 = a at he
      rcases ho with ho | ho
      · exact finish (he.symm ▸ ho) hbump (he.symm ▸ hp.1.1) (he.symm ▸ hp.2.subset) hd.symm
      · have h : S.Ω.IsClockwiseSeq ([d, b, c] ++ [a]) := ho
        exact finish (he.symm ▸ h.append_comm) (symmBump hbump)
          (he.symm ▸ hp.1.1) (he.symm ▸ hp.2.subset) hd.symm
    · change t 0 = b at he
      have hPbar := hp.2.subset.trans (pair_comm a b).subset
      rcases ho with ho | ho
      · have h : S.Ω.IsClockwiseSeq ([a, c] ++ [b, d]) := ho
        exact finish (he.symm ▸ h.append_comm) (symmBump hbump)
          (he.symm ▸ hp.1.1.symm) (he.symm ▸ hPbar) hd.symm
      · have h : S.Ω.IsClockwiseSeq ([d] ++ [b, c, a]) := ho
        exact finish (he.symm ▸ h.append_comm) hbump
          (he.symm ▸ hp.1.1.symm) (he.symm ▸ hPbar) hd.symm
  exact hz.elim (extract hp' hq' hd ho) (extract hq' hp' hd.symm (CyclicPerm.Crosses.symm S.Ω ho))

/-- Give the attachment the place of the cut in the boundary order of
the ambient society. An ordered exterior linkage then turns a cross of
the augmented cap into a linearly bracketed spoke and bump. -/
theorem rural_or_bracketed_spoke_of_linked_cap {A : Society V E} {n : ℕ}
    {t : Fin (n + 1) → V} (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = S.Ω.bar)
    (hnc : ¬ ∃ P Q, (S.deleteBarVertex (t 0)).IsCross P Q) (hc : A.IsKConnected 4)
    (hA : A.G ≤ S.G) (hlink : HasOrderedTruncationLinkage S A) :
    A.IsRuralSociety ∨ ∃ (a c b : Fin (n + 1)) (P Q : Graph V E),
      a < c ∧ c < b ∧ IsBump S P (t a) (t b) ∧
      IsGraphPathWithEnds S.G Q (t 0) (t c) ∧
      V(Q) ∩ S.Ω.bar ⊆ {t 0, t c} ∧ Disjoint V(P) V(Q) := by
  by_cases hcross : ∃ P Q, A.IsCross P Q
  · obtain ⟨P, Q, hpq⟩ := hcross
    obtain ⟨f, R, hR, hd, ho⟩ := hlink
    have order (a b c d : V) (h : A.Ω.Crosses a b c d) : S.Ω.Crosses (f a) (f b) (f c) (f d) := by
      rcases h with h | h
      · exact Or.inl ((ho _ h.2.1).mp h)
      · exact Or.inr ((ho _ h.2.1).mp h)
    exact Or.inr (bracketed_spoke_of_cross_at_boundary_cut ht hbar hnc
      (cross_lifts_along_disjoint_boundary_paths hA f R (fun v hv => (hR v hv).1)
        order (fun v hv => (hR v hv).2.1) (fun v hv => (hR v hv).2.2.1.subset) hd hpq))
  · exact Or.inl (rural_of_no_cross hc hcross)

/-- In the society with the common attachment restored and marked on the
boundary, a minimum cap enlarged by that attachment has a linked boundary.
The new boundary position is the pullback of the attachment's mark. -/
theorem link_augmented_minimum_cap {z : V} {A B G : Graph V E} {X Y : Set V}
    (hs : IsGraphSeparation T.G A B) (hX : X ⊆ V(A)) (hY : Y ⊆ V(B)) (hYbar : Y ⊆ T.Ω.bar)
    (hmin : ∀ L R, IsGraphSeparation T.G L R → X ⊆ V(L) → Y ⊆ V(R) →
      (V(A) ∩ V(B)).ncard ≤ (V(L) ∩ V(R)).ncard)
    (hTS : T.G ≤ S.G) (hzT : z ∉ V(T.G)) (hzS : z ∈ S.Ω.bar)
    (hΩ : S.Ω.bar = insert z T.Ω.bar) (hG : G ≤ S.G)
    (hVG : V(G) = insert z V(A)) :
    ∃ (C : Society V E), C.G = G ∧
      C.Ω.bar = insert z (V(A) ∩ (V(B) ∪ T.Ω.bar)) ∧
      HasOrderedTruncationLinkage S C := by
  classical
  let D := V(A) ∩ (V(B) ∪ T.Ω.bar)
  let W := insert z D
  have hzD : z ∉ D := fun h => hzT (hs.1.vertexSet_mono h.1)
  have hWT : W ⊆ V(G) := by
    rw [hVG]
    exact insert_subset_insert inter_subset_left
  obtain ⟨g, L, hL, hd⟩ := exterior_linkage_of_minimum_separation hs hX hY hYbar hmin
  have shorten (v : D) :
      ∃ (u : V) (P : Graph V E), u ∈ T.Ω.bar ∧ P ≤ L v ∧
        IsGraphPathWithEnds T.G P v u ∧ V(P) ∩ T.Ω.bar = {u} := by
    have h := hL v v.property
    obtain ⟨u, hu, P, hPL, hP, hb, _⟩ := h.2.1.exists_first_hit
      (show (V(L v) ∩ T.Ω.bar).Nonempty from ⟨g v, h.2.1.right_mem, h.1⟩)
    exact ⟨u, P, hu.2, hPL, hP.mono h.2.1.le, hb⟩
  choose g' P' hg hPL hP hPbar using shorten
  let f (v : V) := if hv : v ∈ D then g' ⟨v, hv⟩ else z
  let P (v : V) := if hv : v ∈ D then P' ⟨v, hv⟩
    else walkSubgraph (GraphWalk.nil (S.bar_subset hzS))
  have hPz : V(P z) = {z} := by simp [P, hzD, vertexSet_walkSubgraph, GraphWalk.support]
  have hinfo' (v : D) :
      f v ∈ T.Ω.bar ∧ P v ≤ L v ∧ IsGraphPathWithEnds T.G (P v) v (f v)
        ∧ V(P v) ∩ T.Ω.bar = {f v} := by
    simpa only [f, P, dite_eq_left v.property] using ⟨hg v, hPL v, hP v, hPbar v⟩
  have info (v : V) (hv : v ∈ W) : f v ∈ S.Ω.bar ∧
      IsGraphPathWithEnds S.G (P v) v (f v) ∧ V(P v) ∩ V(G) = {v} ∧ V(P v) ∩ S.Ω.bar = {f v} := by
    rcases (mem_insert_iff.mp hv) with hvz | hvD
    · subst v
      rw [show f z = z from dite_eq_right hzD]
      refine ⟨hzS, ?_, ?_, ?_⟩
      · simpa only [P, dite_eq_right hzD] using
          (isGraphPathWithEnds_walkSubgraph (W := GraphWalk.nil (S.bar_subset hzS))
            (List.nodup_singleton z))
      · rw [hPz]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr (hWT hv))
      · rw [hPz]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr hzS)
    · have h := hinfo' ⟨v, hvD⟩
      have hzP : z ∉ V(P v) := fun h' => hzT (h.2.2.1.le.vertexSet_mono h')
      refine ⟨hΩ.symm ▸ mem_insert_of_mem _ h.1, h.2.2.1.mono hTS, ?_, ?_⟩
      · apply subset_antisymm
        · rintro w ⟨hwP, hwG⟩
          have hwG' : w ∈ insert z V(A) := hVG ▸ hwG
          have hwA := (mem_insert_iff.mp hwG').resolve_left (fun he => hzP (he ▸ hwP))
          exact (hL v hvD).2.2 ▸ (show w ∈ V(L v) ∩ V(A) from ⟨h.2.1.vertexSet_mono hwP, hwA⟩)
        · exact singleton_subset_iff.mpr ⟨h.2.2.1.left_mem, hWT hv⟩
      · rw [hΩ, insert_eq, inter_union_distrib_left, (disjoint_singleton_right.mpr hzP).inter_eq, empty_union]
        exact h.2.2.2
  have hdis : W.Pairwise fun v w => Disjoint V(P v) V(P w) := by
    intro v hv w hw hne
    rcases mem_insert_iff.mp hv with rfl | hvD
    · have hwD := (mem_insert_iff.mp hw).resolve_left hne.symm
      rw [hPz, disjoint_singleton_left]
      exact fun h => hzT ((hinfo' ⟨w, hwD⟩).2.2.1.le.vertexSet_mono h)
    rcases mem_insert_iff.mp hw with rfl | hwD
    · rw [hPz, disjoint_singleton_right]
      exact fun h => hzT ((hinfo' ⟨v, hvD⟩).2.2.1.le.vertexSet_mono h)
    exact (hd hvD hwD hne).mono (hinfo' ⟨v, hvD⟩).2.1.vertexSet_mono (hinfo' ⟨w, hwD⟩).2.1.vertexSet_mono
  have hfin : W.Finite := S.finite_V.subset (hWT.trans hG.vertexSet_mono)
  have hinj : InjOn f W := by
    intro v hv w hw he
    by_contra hne
    exact Set.disjoint_left.mp (hdis hv hw hne) (info v hv).2.1.right_mem (he.symm ▸ (info w hw).2.1.right_mem)
  obtain ⟨Ω, hb, ho⟩ := exists_boundary_pullback S.Ω hfin f hinj (fun v hv => (info v hv).1)
  let C : Society V E := ⟨G, Ω, S.finite_V.subset hG.vertexSet_mono,
    S.finite_E.subset hG.edgeSet_mono, hb.symm ▸ hWT⟩
  exact ⟨C, rfl, hb, f, P, fun v hv => info v (hb ▸ hv), hb.symm ▸ hdis,
    fun L hL => ho L (fun v hv => hb ▸ hL v hv)⟩

/-- Pull back the boundary order along specified exterior arms. Every
projected path stays in the augmented cap or its given exterior arms. -/
theorem link_augmented_cap_of_exterior_paths
    {U T : Society V E} {z : V} {A B G : Graph V E}
    (hTU : T.G ≤ U.G) (hzT : z ∉ V(T.G))
    (hUΩ : U.Ω.bar = insert z T.Ω.bar) (hG : G ≤ U.G) (hVG : V(G) = insert z V(A))
    {f : V → V} {M : V → Graph V E}
    (hM : ∀ w ∈ V(A) ∩ V(B), f w ∈ T.Ω.bar ∧ IsGraphPathWithEnds T.G (M w) w (f w) ∧
      V(M w) ∩ V(A) = {w} ∧ V(M w) ∩ T.Ω.bar = {f w})
    (hd : (V(A) ∩ V(B)).Pairwise fun v w => Disjoint V(M v) V(M w)) :
    ∃ (C : Society V E) (g : V → V) (P : V → Graph V E),
      C.G = G ∧ C.Ω.bar = insert z (V(A) ∩ (V(B) ∪ T.Ω.bar)) ∧
      (∀ w ∈ C.Ω.bar, g w ∈ U.Ω.bar ∧ IsGraphPathWithEnds U.G (P w) w (g w) ∧
        V(P w) ∩ V(C.G) = {w} ∧ V(P w) ∩ U.Ω.bar = {g w}) ∧
      C.Ω.bar.Pairwise (fun v w => Disjoint V(P v) V(P w)) ∧
      (∀ L, (∀ w ∈ L, w ∈ C.Ω.bar) → (C.Ω.IsClockwiseSeq L ↔ U.Ω.IsClockwiseSeq (L.map g))) ∧
      (∀ w ∈ C.Ω.bar, V(P w) ⊆ insert z (V(A) ∪ ⋃ w : ↥(V(A) ∩ V(B)), V(M w))) := by
  classical
  let K := V(A) ∩ V(B)
  let D := insert z (V(A) ∩ (V(B) ∪ T.Ω.bar))
  have hDG : D ⊆ V(G) := hVG.symm ▸ insert_subset_insert inter_subset_left
  have hDU := hDG.trans hG.vertexSet_mono
  let g (v : V) := if v ∈ K then f v else v
  let P (v : V) := if v ∈ K then M v
    else if h : v ∈ V(U.G) then walkSubgraph (GraphWalk.nil h) else U.G
  have hs {v : V} (hv : v ∈ D) (hn : v ∉ K) : V(P v) = {v} := by
    simp [P,hn,hDU hv,vertexSet_walkSubgraph,GraphWalk.support]
  have info (v : V) (hv : v ∈ D) : g v ∈ U.Ω.bar ∧
      IsGraphPathWithEnds U.G (P v) v (g v) ∧ V(P v) ∩ V(G) = {v} ∧
      V(P v) ∩ U.Ω.bar = {g v} := by
    by_cases h : v ∈ K
    · have hzP : z ∉ V(M v) := fun h' => hzT ((hM v h).2.1.le.vertexSet_mono h')
      simp only [g,P,ite_eq_left h]
      refine ⟨hUΩ.symm ▸ mem_insert_of_mem _ (hM v h).1, (hM v h).2.1.mono hTU, ?_, ?_⟩
      · rw [hVG, insert_eq, inter_union_distrib_left, (disjoint_singleton_right.mpr hzP).inter_eq,empty_union]
        exact (hM v h).2.2.1
      · rw [hUΩ, insert_eq, inter_union_distrib_left, (disjoint_singleton_right.mpr hzP).inter_eq,empty_union]
        exact (hM v h).2.2.2
    · have hbar : v ∈ U.Ω.bar := by
        rw [hUΩ]
        rcases hv with rfl | ⟨hv,hvB | hvT⟩
        · exact mem_insert _ _
        · exact (h ⟨hv,hvB⟩).elim
        · exact mem_insert_of_mem _ hvT
      have hf : g v = v := ite_eq_right h
      rw [hf]
      refine ⟨hbar, ?_, ?_, ?_⟩
      · simpa only [P,ite_eq_right h,dite_eq_left (hDU hv)] using
          (isGraphPathWithEnds_walkSubgraph (W := GraphWalk.nil (hDU hv)) (List.nodup_singleton v))
      · rw [hs hv h, inter_eq_left.mpr (singleton_subset_iff.mpr (hDG hv))]
      · rw [hs hv h, inter_eq_left.mpr (singleton_subset_iff.mpr hbar)]
  have hdis : D.Pairwise (fun v w => Disjoint V(P v) V(P w)) := by
    intro v hv w hw hne
    have single {x y : V} (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y) (hn : x ∉ K) :
        Disjoint V(P x) V(P y) := by
      rw [hs hx hn,disjoint_singleton_left]
      exact fun h => hne (mem_singleton_iff.mp ((info y hy).2.2.1 ▸ ⟨h,hDG hx⟩))
    by_cases hv' : v ∈ K
    · by_cases hw' : w ∈ K
      · simpa only [P,ite_eq_left hv',ite_eq_left hw'] using hd hv' hw' hne
      · exact (single hw hv hne.symm hw').symm
    · exact single hv hw hne hv'
  have hinj : InjOn g D := by
    intro v hv w hw he
    by_contra hn
    exact Set.disjoint_left.mp (hdis hv hw hn) (info v hv).2.1.right_mem
      (he.symm ▸ (info w hw).2.1.right_mem)
  obtain ⟨Ω,hbar,ho⟩ := exists_boundary_pullback U.Ω (U.finite_V.subset hDU) g hinj
    (fun v hv => (info v hv).1)
  let C : Society V E := ⟨G,Ω,U.finite_V.subset hG.vertexSet_mono,
    U.finite_E.subset hG.edgeSet_mono,hbar.symm ▸ hDG⟩
  refine ⟨C,g,P,rfl,hbar,fun v hv => info v (hbar ▸ hv),hbar.symm ▸ hdis,
    (fun L hL => ho L (fun v hv => hbar ▸ hL v hv)),?_⟩
  intro w hw
  have hw' : w ∈ D := hbar ▸ hw
  by_cases h : w ∈ K
  · rw [show P w = M w from ite_eq_left h]
    exact fun v hv => Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨w,h⟩,hv⟩))
  · rw [hs hw' h]
    exact singleton_subset_iff.mpr ((hVG ▸ hDG hw').elim Or.inl (fun h => Or.inr (Or.inl h)))

theorem OrderedMinimumBumpRegions.link_augmented_cap {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) {z : V} {G : Graph V E}
    (hTS : T.G ≤ S.G) (hzT : z ∉ V(T.G)) (hzS : z ∈ S.Ω.bar)
    (hΩ : S.Ω.bar = insert z T.Ω.bar) (hG : G ≤ S.G)
    (hVG : V(G) = insert z V(R.left i)) :
    ∃ (A : Society V E), A.G = G ∧
      A.Ω.bar = insert z (V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar)) ∧
      HasOrderedTruncationLinkage S A :=
  link_augmented_minimum_cap (R.separation i) (R.roots_left i) (R.complement_right i)
    sdiff_subset (R.minimum i) hTS hzT hzS hΩ hG hVG

/-- Enlarge the cap by the sole strict attachment, retaining edges between
the attachment and old interface in the other side. -/
theorem single_attachment_cap_separation_clean {A B : Graph V E} {Z : Set V} {z : V}
    (hTG : T.G = deleteVertices S.G Z) (hsep : IsGraphSeparation T.G A B)
    (hzZ : z ∈ Z) (hz : z ∈ V(S.G)) (ha : regionInteriorAttachments S A B Z ⊆ {z}) :
    ∃ C D : Graph V E, IsGraphSeparation S.G C D ∧
      V(C) = insert z V(A) ∧ V(D) = V(S.G) \ (V(A) \ V(B)) ∧
      V(C) ∩ V(D) = insert z (V(A) ∩ V(B)) ∧ V(C) \ V(D) = V(A) \ V(B) ∧
      A ≤ C ∧ (∀ e a b, S.G.IsLink e a b → a ∈ V(A) \ V(B) → C.IsLink e a b) ∧
      deleteVertices C {z} = A ∧ (∀ y, C.Adj z y → y ∈ V(A) \ V(B)) := by
  let C₀ := S.G.induce (insert z V(A))
  let U := deleteVertices S.G (V(A) \ V(B))
  let C := C₀.deleteEdges (E(U) \ E(A))
  let D := U.deleteEdges E(C)
  have hT := hTG ▸ deleteVertices_le S.G Z
  have hA : A ≤ S.G := hsep.1.trans hT
  have hB : B ≤ S.G := hsep.2.1.trans hT
  have hAZ : V(A) ⊆ V(S.G) \ Z := fun _ h =>
    (show _ ∈ V(deleteVertices S.G Z) from hTG ▸ hsep.1.vertexSet_mono h)
  have hzA : z ∉ V(A) := fun h => (hAZ h).2 hzZ
  have hC₀ : C₀ ≤ S.G := induce_le (insert_subset hz hA.vertexSet_mono)
  have hC : C ≤ S.G := deleteEdges_le.trans hC₀
  have hD : D ≤ S.G := deleteEdges_le.trans (deleteVertices_le _ _)
  have hCv : V(C) = insert z V(A) := rfl
  have hDv : V(D) = V(S.G) \ (V(A) \ V(B)) := rfl
  have inside {e : E} {a b : V} (hab : S.G.IsLink e a b) (has : a ∈ V(A) \ V(B)) : e ∈ E(C) := by
    have heB : e ∉ E(B) := fun he => has.2 ((hB.isLink_iff he).mpr hab).left_mem
    have hb : b ∈ insert z V(A) := by
      by_cases hbZ : b ∈ Z
      · exact Or.inl (mem_singleton_iff.mp (ha ⟨hbZ, a, has, e, hab⟩))
      · have heT : T.G.IsLink e a b :=
          hTG.symm ▸ (deleteVertices_isLink _ _).mpr ⟨hab, (hAZ has.1).2, hbZ⟩
        have heA : e ∈ E(A) := ((hsep.2.2.2.1.symm ▸ heT.edge_mem : e ∈ E(A) ∪ E(B))).resolve_right heB
        exact Or.inr ((hsep.1.isLink_iff heA).mpr heT).right_mem
    exact ⟨⟨a, b, hab, mem_insert_of_mem _ has.1, hb⟩, fun h =>
      ((deleteVertices_le S.G (V(A) \ V(B))).isLink_iff h.1).mpr hab |>.left_mem |>.2 <| has⟩
  refine ⟨C, D, ⟨hC, hD, ?_, ?_, disjoint_sdiff_right⟩, hCv, hDv, ?_, ?_, ?_,
    (fun e a b he hv => (hC.isLink_iff (inside he hv)).mpr he), ?_, ?_⟩
  · refine (union_subset hC.vertexSet_mono hD.vertexSet_mono).antisymm ?_
    intro v hv
    by_cases ha : v ∈ V(A)
    · exact Or.inl (hCv.symm ▸ mem_insert_of_mem _ ha)
    · exact Or.inr (hDv.symm ▸ ⟨hv, fun h => ha h.1⟩)
  · refine (union_subset hC.edgeSet_mono hD.edgeSet_mono).antisymm ?_
    intro e he
    by_cases heC : e ∈ E(C)
    · exact Or.inl heC
    obtain ⟨a, b, hab⟩ := S.G.exists_isLink_of_mem_edgeSet he
    refine Or.inr ⟨((deleteVertices_isLink _ _).mpr ⟨hab, ?_, ?_⟩).edge_mem, heC⟩
    · exact fun ha => heC (inside hab ha)
    · exact fun hb => heC (inside hab.symm hb)
  · rw [hCv, hDv]
    ext v
    constructor
    · rintro ⟨hv | hv, hvD⟩
      · exact Or.inl hv
      · exact Or.inr ⟨hv, by by_contra h; exact hvD.2 ⟨hv, h⟩⟩
    · rintro (rfl | ⟨hvA, hvB⟩)
      · exact ⟨Or.inl rfl, hz, fun h => hzA h.1⟩
      · exact ⟨Or.inr hvA, hA.vertexSet_mono hvA, fun h => h.2 hvB⟩
  · rw [hCv, hDv]
    ext v
    constructor
    · rintro ⟨hv | hv, hvD⟩
      · subst v
        exact (hvD ⟨hz, fun h => hzA h.1⟩).elim
      · exact ⟨hv, fun hvB => hvD ⟨hA.vertexSet_mono hv, fun h => h.2 hvB⟩⟩
    · rintro ⟨hv, hvB⟩
      exact ⟨Or.inr hv, fun h => h.2 ⟨hv, hvB⟩⟩
  · refine ⟨fun _ h => hCv.symm ▸ mem_insert_of_mem _ h, fun e a b he => ?_⟩
    exact (hC.isLink_iff
      (show e ∈ E(C) from ⟨⟨a, b, he.mono hA, mem_insert_of_mem _ he.left_mem,
        mem_insert_of_mem _ he.right_mem⟩, fun h => h.2 he.edge_mem⟩)).mpr (he.mono hA)

  · refine (Compatible.of_le_le ((deleteVertices_le C {z}).trans hC) hA).ext ?_ ?_
    · change V(C) \ {z} = V(A)
      rw [hCv]
      apply subset_antisymm
      · rintro v ⟨hv, hzv⟩
        exact (mem_insert_iff.mp hv).resolve_left (fun he => hzv (mem_singleton_iff.mpr he))
      · exact fun v hv => ⟨mem_insert_of_mem _ hv, fun he => hzA ((mem_singleton_iff.mp he) ▸ hv)⟩
    · ext e
      constructor
      · intro he
        obtain ⟨u, v, h⟩ := (deleteVertices C {z}).exists_isLink_of_mem_edgeSet he
        obtain ⟨h₁, huz, hvz⟩ := (deleteVertices_isLink _ _).mp h
        have hu : u ∈ V(A) := (mem_insert_iff.mp (hCv ▸ h₁.left_mem)).resolve_left huz
        have hv : v ∈ V(A) := (mem_insert_iff.mp (hCv ▸ h₁.right_mem)).resolve_left hvz
        have hT' : T.G.IsLink e u v :=
          hTG.symm ▸ (deleteVertices_isLink _ _).mpr ⟨h₁.mono hC, (hAZ hu).2, (hAZ hv).2⟩
        rcases (show e ∈ E(A) ∪ E(B) from hsep.2.2.2.1.symm ▸ hT'.edge_mem) with heA | heB
        · exact heA
        · have hB' := (hsep.2.1.isLink_iff heB).mpr hT'
          have heU : e ∈ E(U) := ((deleteVertices_isLink _ _).mpr
            ⟨h₁.mono hC, fun hu' => hu'.2 hB'.left_mem, fun hv' => hv'.2 hB'.right_mem⟩).edge_mem
          by_contra heA
          exact h₁.edge_mem.2 ⟨heU, heA⟩
      · intro heA
        obtain ⟨u, v, h⟩ := A.exists_isLink_of_mem_edgeSet heA
        have hC' : C.IsLink e u v := (hC.isLink_iff
          (show e ∈ E(C) from ⟨⟨u, v, h.mono hA, mem_insert_of_mem _ h.left_mem,
            mem_insert_of_mem _ h.right_mem⟩, fun h => h.2 heA⟩)).mpr (h.mono hA)
        exact ((deleteVertices_isLink C {z}).mpr
          ⟨hC', fun he => hzA ((mem_singleton_iff.mp he) ▸ h.left_mem),
            fun he => hzA ((mem_singleton_iff.mp he) ▸ h.right_mem)⟩).edge_mem
  · rintro y ⟨e, he⟩
    by_contra hy
    have hS := he.mono hC
    have heU : e ∈ E(U) := ((deleteVertices_isLink _ _).mpr
      ⟨hS, fun hz' => hzA hz'.1, hy⟩).edge_mem
    exact he.edge_mem.2 ⟨heU, fun h => hzA ((hA.isLink_iff h).mpr hS).left_mem⟩

/-- Put the sole strict attachment into the interface. Every edge
incident with the old strict interior then belongs to the enlarged cap. -/
theorem single_attachment_cap_separation {A B : Graph V E} {Z : Set V} {z : V}
    (hTG : T.G = deleteVertices S.G Z) (hsep : IsGraphSeparation T.G A B)
    (hzZ : z ∈ Z) (hz : z ∈ V(S.G)) (ha : regionInteriorAttachments S A B Z ⊆ {z}) :
    ∃ C D : Graph V E, IsGraphSeparation S.G C D ∧
      V(C) = insert z V(A) ∧ V(D) = V(S.G) \ (V(A) \ V(B)) ∧
      V(C) ∩ V(D) = insert z (V(A) ∩ V(B)) ∧ V(C) \ V(D) = V(A) \ V(B) ∧
      A ≤ C ∧ ∀ e a b, S.G.IsLink e a b → a ∈ V(A) \ V(B) → C.IsLink e a b := by
  obtain ⟨C, D, hsplit, hCV, hDV, hI, hstrict, hAC, hedges, _, _⟩ :=
    single_attachment_cap_separation_clean hTG hsep hzZ hz ha
  exact ⟨C, D, hsplit, hCV, hDV, hI, hstrict, hAC, hedges⟩

/-- An enlarged minimum cap either links its full interface to the left
roots or contains an unattached minimum subcap for the same boundary sides. -/
theorem augmented_cap_linkage_or_unattached_minimum_subcap
    {A B C D : Graph V E} {X Y Z : Set V} {z : V}
    (hTG : T.G = deleteVertices S.G Z) (hsep : IsGraphSeparation T.G A B)
    (hX : X ⊆ V(A)) (hY : Y ⊆ V(B)) (hz : z ∈ Z)
    (hmin : ∀ A' B', IsGraphSeparation T.G A' B' → X ⊆ V(A') → Y ⊆ V(B') →
      (V(A) ∩ V(B)).ncard ≤ (V(A') ∩ V(B')).ncard)
    (hCD : IsGraphSeparation S.G C D)
    (hCv : V(C) = insert z V(A)) (hDv : V(D) = V(S.G) \ (V(A) \ V(B)))
    (hI : V(C) ∩ V(D) = insert z (V(A) ∩ V(B)))
    (hdel : deleteVertices C {z} = A) :
    (∃ P : Fin ((V(A) ∩ V(B)).ncard + 1) → Graph V E,
      Pairwise (fun i j => Disjoint V(P i) V(P j)) ∧
      ∀ i, IsFromToPath C (P i) X (V(C) ∩ V(D))) ∨
    ∃ A' B', IsGraphSeparation T.G A' B' ∧ X ⊆ V(A') ∧ Y ⊆ V(B') ∧
      (V(A') ∩ V(B')).ncard = (V(A) ∩ V(B)).ncard ∧
      A' ≤ A ∧ V(A') \ V(B') ⊆ V(A) \ V(B) ∧
      regionInteriorAttachments S A' B' Z = ∅ := by
  let K := V(A) ∩ V(B)
  let I := V(C) ∩ V(D)
  have hT : T.G ≤ S.G := hTG ▸ deleteVertices_le _ _
  have offZ {v : V} (hv : v ∈ V(T.G)) : v ∉ Z :=
    (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hv).2
  have hXC : X ⊆ V(C) := hX.trans (hCv.symm ▸ subset_insert z V(A))
  have hYD : Y ⊆ V(D) := fun _ hv => hDv.symm ▸
    ⟨hT.vertexSet_mono (hsep.2.1.vertexSet_mono (hY hv)), fun h => h.2 (hY hv)⟩
  let : Finite V(C) := (S.finite_V.subset hCD.1.vertexSet_mono).to_subtype
  rcases exists_fromToPaths_or_graphSeparation hXC (inter_subset_left : I ⊆ V(C))
      (K.ncard + 1) with hp | ⟨G, H, hGH, _, hXG, hIH, hsmall⟩
  · exact Or.inl hp
  let R := subgraphUnion S.G H D
  have hHS := hGH.2.1.trans hCD.1
  have hGS := hGH.1.trans hCD.1
  have hGD : IsGraphSeparation S.G G R := by
    refine ⟨hGS, subgraphUnion_le hHS hCD.2.1, ?_, ?_, ?_⟩
    · rw [vertexSet_subgraphUnion, ← union_assoc, hGH.2.2.1, hCD.2.2.1]
    · rw [edgeSet_subgraphUnion hHS hCD.2.1, ← union_assoc, hGH.2.2.2.1, hCD.2.2.2.1]
    · rw [edgeSet_subgraphUnion hHS hCD.2.1, disjoint_union_right]
      exact ⟨hGH.2.2.2.2, hCD.2.2.2.2.mono_left hGH.1.edgeSet_mono⟩
  have hYR : Y ⊆ V(R) := hYD.trans subset_union_right
  have hmeet : V(G) ∩ V(R) = V(G) ∩ V(H) := by
    rw [vertexSet_subgraphUnion, inter_union_distrib_left]
    exact union_eq_left.mpr fun _ hv => ⟨hv.1, hIH ⟨hGH.1.vertexSet_mono hv.1, hv.2⟩⟩
  let A' := deleteVertices G Z
  let B' := deleteVertices R Z
  have hs' : IsGraphSeparation T.G A' B' := hTG.symm ▸ delete_separation hGD Z
  have hXA' : X ⊆ V(A') := fun _ hv => ⟨hXG hv, offZ (hsep.1.vertexSet_mono (hX hv))⟩
  have hYB' : Y ⊆ V(B') := fun _ hv => ⟨hYR hv, offZ (hsep.2.1.vertexSet_mono (hY hv))⟩
  have hcut : V(A') ∩ V(B') = (V(G) ∩ V(H)) \ Z := by
    change (V(G) \ Z) ∩ (V(R) \ Z) = _
    rw [← hmeet]
    ext v
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  have hfin : (V(G) ∩ V(H)).Finite :=
    S.finite_V.subset (inter_subset_left.trans hGS.vertexSet_mono)
  have hle : (V(A') ∩ V(B')).ncard ≤ (V(G) ∩ V(H)).ncard :=
    ncard_le_ncard (hcut.symm ▸ sdiff_subset) hfin
  have hge : K.ncard ≤ (V(A') ∩ V(B')).ncard := hmin A' B' hs' hXA' hYB'
  have heq : (V(A') ∩ V(B')).ncard = K.ncard := by omega
  have hsame : V(A') ∩ V(B') = V(G) ∩ V(H) :=
    eq_of_subset_of_ncard_le (hcut.symm ▸ sdiff_subset) (by omega) hfin
  have hzH : z ∈ V(H) := hIH (hI.symm ▸ mem_insert z _)
  have hzG : z ∉ V(G) := fun h =>
    (show z ∉ Z from (hcut ▸ (hsame.symm ▸ (show z ∈ V(G) ∩ V(H) from ⟨h, hzH⟩) :
      z ∈ V(A') ∩ V(B'))).2) hz
  have hGA : G ≤ A := hdel ▸ le_deleteVertices hGH.1 (disjoint_singleton_right.mpr hzG)
  have hA'A := (deleteVertices_le G Z).trans hGA
  have hstrict : V(A') \ V(B') ⊆ V(A) \ V(B) := by
    intro v hv
    refine ⟨hA'A.vertexSet_mono hv.1, fun hvB => hv.2 ?_⟩
    have hvD : v ∈ V(D) := hDv.symm ▸
      ⟨hGD.1.vertexSet_mono hv.1.1, fun h => h.2 hvB⟩
    exact ⟨Or.inr hvD, hv.1.2⟩
  have hno : regionInteriorAttachments S A' B' Z = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro w ⟨hw, v, hv, e, he⟩
    have hvR : v ∉ V(R) := fun h => hv.2 ⟨h, hv.1.2⟩
    have heG : e ∈ E(G) := (hGD.2.2.2.1.symm ▸ he.edge_mem : e ∈ E(G) ∪ E(R)).resolve_right
      (fun h => hvR ((hGD.2.1.isLink_iff h).mpr he).left_mem)
    have hwC := hGH.1.vertexSet_mono ((hGS.isLink_iff heG).mpr he).right_mem
    rcases mem_insert_iff.mp (hCv ▸ hwC) with rfl | hwA
    · exact hzG ((hGS.isLink_iff heG).mpr he).right_mem
    · exact offZ (hsep.1.vertexSet_mono hwA) hw
  exact Or.inr ⟨A', B', hs', hXA', hYB', heq, hA'A, hstrict, hno⟩

/-- The sole-attachment region admits the augmented boundary order pulled
back from the ambient exterior linkage. Its connectivity includes the
interface and all old boundary vertices on the cap side. -/
private theorem exists_linked_single_attachment_minimum_cap
    {U : Society V E} {A B : Graph V E} {z : V} {X Y Z : Set V}
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hz : z ∈ Z)
    (hsep : IsGraphSeparation T.G A B) (hX : X ⊆ V(A)) (hY : Y ⊆ V(B)) (hYbar : Y ⊆ T.Ω.bar)
    (hmin : ∀ L R, IsGraphSeparation T.G L R → X ⊆ V(L) → Y ⊆ V(R) →
      (V(A) ∩ V(B)).ncard ≤ (V(L) ∩ V(R)).ncard)
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (ha : regionInteriorAttachments S A B Z ⊆ {z})
    (hUG : U.G = deleteVertices S.G (Z \ {z})) (hUΩ : U.Ω.bar = insert z T.Ω.bar) :
    ∃ (C : Society V E) (D : Graph V E), IsGraphSeparation S.G C.G D ∧
      V(C.G) = insert z V(A) ∧ V(D) = V(S.G) \ (V(A) \ V(B)) ∧
      V(C.G) ∩ V(D) = insert z (V(A) ∩ V(B)) ∧
      V(C.G) \ V(D) = V(A) \ V(B) ∧
      C.Ω.bar = insert z (V(A) ∩ (V(B) ∪ T.Ω.bar)) ∧
      C.IsKConnected 6 ∧ C.G ≤ U.G ∧ HasOrderedTruncationLinkage U C ∧ A ≤ C.G ∧
      (∀ e a b, S.G.IsLink e a b → a ∈ V(A) \ V(B) → C.G.IsLink e a b) ∧
      deleteVertices C.G {z} = A ∧ (∀ y, C.G.Adj z y → y ∈ V(A) \ V(B)) := by
  obtain ⟨G, D, hs, hGv, hDv, hi, hstrict, hAG, hlinks, hdel, hadj⟩ :=
    single_attachment_cap_separation_clean hTG hsep hz (hZ hz) ha
  have hT : T.G ≤ S.G := hTG ▸ deleteVertices_le _ _
  have offZ : V(T.G) ⊆ V(S.G) \ Z := fun v hv =>
    (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hv)
  have toU {G : Graph V E} (hle : G ≤ S.G) (havoid : Disjoint V(G) (Z \ {z})) : G ≤ U.G := by
    rw [hUG]
    have hnot {v : V} (hv : v ∈ V(G)) : v ∉ Z \ {z} := Set.disjoint_left.mp havoid hv
    exact ⟨fun _ hv => ⟨hle.vertexSet_mono hv, hnot hv⟩, fun _ _ _ he =>
      (deleteVertices_isLink _ _).mpr ⟨he.mono hle, hnot he.left_mem, hnot he.right_mem⟩⟩
  have hTU := toU hT (Set.disjoint_left.mpr fun v hv h => (offZ hv).2 h.1)
  have hGU := toU hs.1 (Set.disjoint_left.mpr fun v hv hz' => by
    rcases (mem_insert_iff.mp (show v ∈ insert z V(A) from hGv ▸ hv)) with he | hv'
    · exact hz'.2 he
    · exact (offZ (hsep.1.vertexSet_mono hv')).2 hz'.1)
  have hzT : z ∉ V(T.G) := fun h => (offZ h).2 hz
  have hzU : z ∈ U.Ω.bar := hUΩ.symm ▸ mem_insert z _
  obtain ⟨C, hCG, hCΩ, hl⟩ :=
    link_augmented_minimum_cap hsep hX hY hYbar hmin hTU hzT hzU hUΩ hGU hGv
  refine ⟨C, D, hCG.symm ▸ hs, hCG.symm ▸ hGv, hDv, hCG.symm ▸ hi, hCG.symm ▸ hstrict,
    hCΩ, ?_, hCG.symm ▸ hGU, hl, hCG.symm ▸ hAG, hCG.symm ▸ hlinks, hCG.symm ▸ hdel, hCG.symm ▸ hadj⟩
  refine region_connected_of_few_attachments (B := D) (Z := ∅) (a := 0) hc (empty_subset _) (by omega) ?_ ?_ ?_
  · have he : deleteVertices S.G ∅ = S.G := (deleteVertices_le _ _).antisymm
      ⟨fun _ h => ⟨h, by simp⟩, fun _ _ _ h =>
        (deleteVertices_isLink _ _).mpr ⟨h, by simp, by simp⟩⟩
    rw [he, hCG]
    exact hs
  · rintro v ⟨hvC, hvD | hvΩ⟩
    · have hv : v ∈ insert z (V(A) ∩ V(B)) := hi ▸
        (show v ∈ V(G) ∩ V(D) from ⟨hCG ▸ hvC, hvD⟩)
      rw [hCΩ]
      rcases mem_insert_iff.mp hv with he | ⟨hA, hB⟩
      · exact mem_insert_iff.mpr (Or.inl he)
      · exact mem_insert_of_mem _ ⟨hA, Or.inl hB⟩
    · have hv : v ∈ insert z V(A) := hGv ▸ (hCG ▸ hvC)
      rcases mem_insert_iff.mp hv with he | hvA
      · exact hCΩ.symm ▸ mem_insert_iff.mpr (Or.inl he)
      · have hvT := hsep.1.vertexSet_mono hvA
        exact hCΩ.symm ▸ mem_insert_of_mem _ ⟨hvA, Or.inr (hΩ.1.symm ▸ ⟨hvΩ, (offZ hvT).2⟩)⟩
  · simp [regionInteriorAttachments]

theorem OrderedMinimumBumpRegions.exists_linked_single_attachment_cap_clean {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) {U : Society V E} {z : V} {Z : Set V}
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hz : z ∈ Z)
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (ha : regionInteriorAttachments S (R.left i) (R.right i) Z ⊆ {z})
    (hUG : U.G = deleteVertices S.G (Z \ {z})) (hUΩ : U.Ω.bar = insert z T.Ω.bar) :
    ∃ (C : Society V E) (D : Graph V E), IsGraphSeparation S.G C.G D ∧
      V(C.G) = insert z V(R.left i) ∧ V(D) = V(S.G) \ (V(R.left i) \ V(R.right i)) ∧
      V(C.G) ∩ V(D) = insert z (V(R.left i) ∩ V(R.right i)) ∧
      V(C.G) \ V(D) = V(R.left i) \ V(R.right i) ∧
      C.Ω.bar = insert z (V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar)) ∧
      C.IsKConnected 6 ∧ C.G ≤ U.G ∧ HasOrderedTruncationLinkage U C ∧ R.left i ≤ C.G ∧
      (∀ e a b, S.G.IsLink e a b → a ∈ V(R.left i) \ V(R.right i) → C.G.IsLink e a b) ∧
      deleteVertices C.G {z} = R.left i ∧ (∀ y, C.G.Adj z y → y ∈ V(R.left i) \ V(R.right i)) :=
  exists_linked_single_attachment_minimum_cap hc hZ hz (R.separation i)
    (R.roots_left i) (R.complement_right i) sdiff_subset (R.minimum i) hTG hΩ ha hUG hUΩ

/-- Enlarging a normalized cap by its sole attachment keeps the two
corners and gives a linked boundary in the society with that mark restored. -/
theorem NormalizedClosedIntervalCaps.exists_linked_single_attachment_cap
    {n k r : ℕ} {t : Fin n → V} {Z : Set V} {z : V} {U : Society V E}
    (R : NormalizedClosedIntervalCaps S T Z t k r) (i : Fin r)
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hz : z ∈ Z)
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (ha : regionInteriorAttachments S (R.left i) (R.right i) Z ⊆ {z})
    (hUG : U.G = deleteVertices S.G (Z \ {z})) (hUΩ : U.Ω.bar = insert z T.Ω.bar) :
    ∃ (C : Society V E) (D : Graph V E), IsGraphSeparation S.G C.G D ∧
      V(C.G) = insert z V(R.left i) ∧ V(D) = V(S.G) \ (V(R.left i) \ V(R.right i)) ∧
      V(C.G) ∩ V(D) = insert z (V(R.left i) ∩ V(R.right i)) ∧
      C.Ω.bar = insert z (V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar)) ∧
      C.IsKConnected 6 ∧ C.G ≤ U.G ∧ HasOrderedTruncationLinkage U C ∧
      deleteVertices C.G {z} = R.left i := by
  obtain ⟨C, D, hs, hA, hD, hI, _, hbar, hcC, hGU, hl, _, _, hdel, _⟩ :=
    exists_linked_single_attachment_minimum_cap hc hZ hz (R.separation i)
      ((R.left_trace i).symm.subset.trans inter_subset_left)
      ((R.right_trace i).symm.subset.trans inter_subset_left)
      ((R.right_trace i).symm.subset.trans inter_subset_right)
      (R.minimum i) hTG hΩ ha hUG hUΩ
  exact ⟨C, D, hs, hA, hD, hI, hbar, hcC, hGU, hl, hdel⟩

/-- The sole-attachment region admits the augmented boundary order pulled
back from the ambient exterior linkage. Its connectivity includes the
interface and all old boundary vertices on the cap side. -/
theorem OrderedMinimumBumpRegions.exists_linked_single_attachment_cap {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) {U : Society V E} {z : V} {Z : Set V}
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hz : z ∈ Z)
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (ha : regionInteriorAttachments S (R.left i) (R.right i) Z ⊆ {z})
    (hUG : U.G = deleteVertices S.G (Z \ {z})) (hUΩ : U.Ω.bar = insert z T.Ω.bar) :
    ∃ (C : Society V E) (D : Graph V E), IsGraphSeparation S.G C.G D ∧
      V(C.G) = insert z V(R.left i) ∧ V(D) = V(S.G) \ (V(R.left i) \ V(R.right i)) ∧
      V(C.G) ∩ V(D) = insert z (V(R.left i) ∩ V(R.right i)) ∧
      V(C.G) \ V(D) = V(R.left i) \ V(R.right i) ∧
      C.Ω.bar = insert z (V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar)) ∧
      C.IsKConnected 6 ∧ C.G ≤ U.G ∧ HasOrderedTruncationLinkage U C ∧ R.left i ≤ C.G ∧
      ∀ e a b, S.G.IsLink e a b → a ∈ V(R.left i) \ V(R.right i) → C.G.IsLink e a b := by
  obtain ⟨C, D, hs, hCV, hDV, hI, hstrict, hCΩ, hcC, hCU, hl, hLC, hlinks, _, _⟩ :=
    R.exists_linked_single_attachment_cap_clean i hc hZ hz hTG hΩ ha hUG hUΩ
  exact ⟨C, D, hs, hCV, hDV, hI, hstrict, hCΩ, hcC, hCU, hl, hLC, hlinks⟩

private theorem isRestriction_of_common_full_clockwise {Ω Ω' : CyclicPerm V} {L : List V}
    (hL : Ω.IsClockwiseSeq L) (hL' : Ω'.IsClockwiseSeq L) (hbar : {v | v ∈ L} = Ω'.bar) :
    Ω.IsRestriction Ω'.bar Ω' := by
  have him : Ω'.bar ⊆ Ω.bar := hbar ▸ hL.2.1
  refine ⟨(inter_eq_right.mpr him).symm, ?_⟩
  intro v hv
  have hmem : v ∈ {w | w ∈ L} := hbar.symm ▸ hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hnext := hbar ▸ hL'.2.2 i hi
  have hstep : Ω'.FirstHitIn Ω'.bar (L[i]'hi) (Ω' (L[i]'hi)) :=
    ⟨1, le_rfl, rfl, Ω'.toFun_mem hv, by omega⟩
  rw [hstep.unique hnext]
  exact hbar ▸ hL.2.2 i hi

/-- Reinstate one deleted vertex and place it at the cut of an enumeration
of the surviving boundary. Deletion of this first mark remains cross-free. -/
theorem exists_attachment_society_at_boundary_cut {n : ℕ} {t : Fin n → V}
    (ht : T.Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = T.Ω.bar)
    {Z : Set V} {z : V} (hTG : T.G = deleteVertices S.G Z) (hz : z ∈ Z) (hzG : z ∈ V(S.G))
    (hnc : ¬ ∃ P Q, T.IsCross P Q) :
    ∃ U : Society V E, U.G = deleteVertices S.G (Z \ {z}) ∧
      U.Ω.bar = insert z T.Ω.bar ∧ U.Ω.IsClockwiseSeq (List.ofFn (Fin.cons z t)) ∧
      U.Ω.IsRestriction T.Ω.bar T.Ω ∧ ¬ ∃ P Q, (U.deleteBarVertex z).IsCross P Q := by
  classical
  let L := List.ofFn t
  have hLbar : {v | v ∈ L} = T.Ω.bar := by simpa [L, List.mem_ofFn, Set.range] using hbar
  have hzT : z ∉ T.Ω.bar := fun h =>
    (show z ∈ V(deleteVertices S.G Z) from hTG ▸ T.bar_subset h).2 hz
  have hnot : z ∉ L := fun h => hzT (hLbar ▸ h)
  have hnd : (z :: L).Nodup := List.nodup_cons.mpr ⟨hnot, ht.1⟩
  have hne : z :: L ≠ [] := List.cons_ne_nil _ _
  let Ω := CyclicPerm.ofNodupList (z :: L) hnd hne
  have hΩ : Ω.bar = insert z T.Ω.bar := by
    rw [CyclicPerm.ofNodupList_bar, ← hLbar]
    ext v
    exact List.mem_cons
  have hcw : Ω.IsClockwiseSeq (z :: L) := by
    simpa only [Ω, List.append_nil] using
      (CyclicPerm.ofNodupList_isClockwiseSeq_prefix (L₁ := z :: L) (L₂ := [])
        (by simpa only [List.append_nil] using hnd) hne)
  have hres := isRestriction_of_common_full_clockwise
    (hcw.sublist (List.sublist_cons_self _ _)) ht hLbar
  let G := deleteVertices S.G (Z \ {z})
  have hG := deleteVertices_le S.G (Z \ {z})
  have hsub : Ω.bar ⊆ V(G) := by
    rw [hΩ]
    rintro v (rfl | hv)
    · exact ⟨hzG, fun hz' => hz'.2 rfl⟩
    · have hvT : v ∈ V(deleteVertices S.G Z) := hTG ▸ T.bar_subset hv
      exact ⟨hvT.1, fun h => hvT.2 h.1⟩
  let U : Society V E := ⟨G, Ω, S.finite_V.subset hG.vertexSet_mono,
    S.finite_E.subset hG.edgeSet_mono, hsub⟩
  refine ⟨U, rfl, hΩ, ?_, hres, ?_⟩
  · simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ] using hcw
  · rintro ⟨P, Q, h⟩
    obtain ⟨⟨hd, a, b, c, d, hP, hQ, ho⟩, havo⟩ := isCross_deleteBarVertex_iff.mp h
    have fromU {P : Graph V E} {a b : V} (hp : U.IsOmegaPathWithEnds P a b) (hzP : z ∉ V(P)) :
        T.IsOmegaPathWithEnds P a b := by
      have offZ {v : V} (hv : v ∈ V(P)) : v ∉ Z := by
        intro hvZ
        have hvG := hp.1.le.vertexSet_mono hv
        exact hvG.2 ⟨hvZ, fun h => hzP (h ▸ hv)⟩
      have leT : P ≤ T.G := by
        rw [hTG]
        refine ⟨fun v hv => ⟨hG.vertexSet_mono (hp.1.le.vertexSet_mono hv), offZ hv⟩, ?_⟩
        intro e v w he
        exact (deleteVertices_isLink _ _).mpr ⟨he.mono (hp.1.le.trans hG), offZ he.left_mem, offZ he.right_mem⟩
      have ha : a ∈ insert z T.Ω.bar := hΩ ▸ hp.2.2.1
      have hb : b ∈ insert z T.Ω.bar := hΩ ▸ hp.2.2.2
      exact ⟨⟨leT, hp.1.2⟩, hp.2.1, (mem_insert_iff.mp ha).resolve_left (fun h => hzP (h ▸ hp.1.left_mem)),
        (mem_insert_iff.mp hb).resolve_left (fun h => hzP (h ▸ hp.1.right_mem))⟩
    have hp := fromU hP (fun hz => havo (Or.inl hz))
    have hq := fromU hQ (fun hz => havo (Or.inr hz))
    exact hnc ⟨P, Q, hd, a, b, c, d, hp, hq,
      hres.crosses_iff.mpr ⟨hp.2.2.1, hp.2.2.2, hq.2.2.1, hq.2.2.2, ho⟩⟩

/-- Restore an old boundary attachment at its original cyclic position.
Deleting it again leaves the cross-free society. -/
theorem exists_society_restoring_boundary_attachment
    {Z : Set V} {z : V} (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hz : z ∈ Z) (hzΩ : z ∈ S.Ω.bar)
    (hnc : ¬ ∃ P Q, T.IsCross P Q) :
    ∃ U : Society V E, U.G = deleteVertices S.G (Z \ {z}) ∧
      U.Ω.bar = insert z T.Ω.bar ∧ S.Ω.IsRestriction (Z \ {z})ᶜ U.Ω ∧
      ¬ ∃ P Q, (U.deleteBarVertex z).IsCross P Q := by
  classical
  obtain ⟨n, t, ht, hbar, ht₀⟩ := clockwise_enum_from hzΩ
  let L := List.ofFn fun i : Fin n => t i.succ
  let F := L.filter fun v => decide (v ∈ T.Ω.bar)
  have hL : List.ofFn t = z :: L := by rw [List.ofFn_succ, ht₀]
  have hzT : z ∉ T.Ω.bar := fun h => (hΩ.1 ▸ h : z ∈ S.Ω.bar ∩ Zᶜ).2 hz
  have hF (v : V) : v ∈ F ↔ v ∈ T.Ω.bar := by
    simp only [F, List.mem_filter, decide_eq_true_eq]
    refine and_iff_right_of_imp fun hv => ?_
    have hm : v ∈ z :: L :=
      hL ▸ List.mem_ofFn.mpr (show v ∈ range t from hbar.symm ▸ hΩ.bar_subset hv)
    exact (List.mem_cons.mp hm).resolve_left (fun he => hzT (he ▸ hv))
  have hSorder : S.Ω.IsClockwiseSeq (z :: F) :=
    (hL ▸ ht).sublist (List.Sublist.cons_cons z List.filter_sublist)
  have hTorder : T.Ω.IsClockwiseSeq (List.ofFn F.get) := by
    rw [List.ofFn_get]
    exact hΩ.isClockwiseSeq_iff.mpr ⟨fun v hv => (hF v).mp hv,
      hSorder.sublist (List.sublist_cons_self _ _)⟩
  have hTbar : range F.get = T.Ω.bar := by
    ext v
    exact List.mem_iff_get.symm.trans (hF v)
  obtain ⟨U, hUG, hUbar, hUorder, _, hUnc⟩ :=
    exists_attachment_society_at_boundary_cut hTorder hTbar hTG hz (S.bar_subset hzΩ) hnc
  have hUorder' : U.Ω.IsClockwiseSeq (z :: F) := by
    simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_get] using hUorder
  have hFbar : {v | v ∈ z :: F} = U.Ω.bar := by
    rw [hUbar]
    ext v
    simpa only [mem_ofPred_eq, List.mem_cons, mem_insert_iff] using or_congr Iff.rfl (hF v)
  have hrest : U.Ω.bar = S.Ω.bar ∩ (Z \ {z})ᶜ := by
    rw [hUbar, hΩ.1]
    ext v
    simp only [mem_insert_iff, mem_inter_iff, mem_compl_iff, mem_sdiff, mem_singleton_iff]
    by_cases h : v = z
    · simp [h, hzΩ]
    · simp [h]
  exact ⟨U, hUG, hUbar, ⟨hrest,
    (isRestriction_of_common_full_clockwise hSorder hUorder' hFbar).2⟩, hUnc⟩

/-- A block of common marks stays consecutive under an ordered boundary
linkage. The other marks appear in the order of their exterior feet. -/
theorem HasOrderedTruncationLinkage.exists_boundary_block_complement
    {U C : Society V E} (hlink : HasOrderedTruncationLinkage U C) {L M : List V}
    (horder : U.Ω.IsClockwiseSeq (L ++ M)) (hbar : {v | v ∈ L ++ M} = U.Ω.bar)
    (hL : ∀ v ∈ L, v ∈ C.Ω.bar) :
    ∃ K : List V, C.Ω.IsClockwiseSeq (L ++ K) ∧
      {v | v ∈ K} = C.Ω.bar \ {v | v ∈ L} := by
  classical
  obtain ⟨f, P, hp, hd, ho⟩ := hlink
  let J := C.Ω.bar \ {v | v ∈ L}
  let Y := f '' J
  have hfix (v : V) (hv : v ∈ L) : f v = v :=
    (mem_singleton_iff.mp ((hp v (hL v hv)).2.2.2 ▸ (show v ∈ V(P v) ∩ U.Ω.bar from
      ⟨(hp v (hL v hv)).2.1.left_mem, horder.2.1 _ (List.mem_append_left _ hv)⟩))).symm
  have hinj : InjOn f C.Ω.bar := by
    intro v hv w hw he
    by_contra hn
    exact Set.disjoint_left.mp (hd hv hw hn) (hp v hv).2.1.right_mem (he.symm ▸ (hp w hw).2.1.right_mem)
  let O := M.filter fun v => decide (v ∈ Y)
  have hO (v : V) : v ∈ O ↔ v ∈ Y := by
    simp only [O, List.mem_filter, decide_eq_true_eq]
    refine and_iff_right_of_imp ?_
    rintro ⟨w, hw, rfl⟩
    have h := hbar.symm ▸ (hp w hw.1).1
    refine (List.mem_append.mp h).resolve_left fun hv => hw.2 ?_
    have he := hinj hw.1 (hL _ hv) (hfix _ hv).symm
    exact he.symm ▸ hv
  let g (v : V) := if h : v ∈ Y then h.choose else v
  have hg {v : V} (hv : v ∈ Y) : g v ∈ J ∧ f (g v) = v := by
    simpa only [g, dite_eq_left hv] using hv.choose_spec
  let K := O.map g
  have hK : {v | v ∈ K} = J := by
    ext v
    change v ∈ O.map g ↔ v ∈ J
    rw [List.mem_map]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact (hg ((hO b).mp hb)).1
    · intro hv
      have hy : f v ∈ Y := mem_image_of_mem _ hv
      exact ⟨f v, (hO _).mpr hy, hinj (hg hy).1.1 hv.1 (hg hy).2⟩
  refine ⟨K, ?_, hK⟩
  apply (ho _ (fun v hv => (List.mem_append.mp hv).elim (hL v) (fun hv =>
    (show v ∈ J from hK ▸ (show v ∈ {w | w ∈ K} from hv)).1))).mpr
  have hmapL : L.map f = L :=
    (List.map_congr_left (g := id) hfix).trans (List.map_id _)
  have hmapK : K.map f = O := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) fun v hv => (hg ((hO v).mp hv)).2).trans (List.map_id _)
  rw [List.map_append, hmapL, hmapK]
  exact horder.sublist ((List.Sublist.refl L).append List.filter_sublist)

private theorem roots_eq_boundary_of_empty_interface {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) {Z : Set V}
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hi : V(R.left i) ∩ V(R.right i) = ∅) : R.roots i = V(R.left i) ∩ S.Ω.bar := by
  refine Subset.antisymm (fun _ hv => ⟨R.roots_left i hv, hΩ.bar_subset (R.roots_boundary i hv)⟩) ?_
  rintro v ⟨hvA, hvΩ⟩
  by_contra hn
  have hvT := (R.separation i).1.vertexSet_mono hvA
  have hvZ := (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hvT).2
  exact (show v ∈ (∅ : Set V) from hi ▸
    (show v ∈ V(R.left i) ∩ V(R.right i) from ⟨hvA, R.complement_right i ⟨hΩ.1.symm ▸ ⟨hvΩ, hvZ⟩, hn⟩⟩)).elim

private theorem OrderedMinimumBumpRegions.strict_truncation_of_rural_augmented_empty_interface {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) {Z : Set V} {z : V}
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hz : z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z) (hzΩ : z ∉ S.Ω.bar)
    (hi : V(R.left i) ∩ V(R.right i) = ∅) {C : Society V E} {D : Graph V E}
    (hs : IsGraphSeparation S.G C.G D) (hr : C.IsRuralSociety)
    (hDv : V(D) = V(S.G) \ (V(R.left i) \ V(R.right i)))
    (hI : V(C.G) ∩ V(D) = {z}) (hstrict : V(C.G) \ V(D) = V(R.left i) \ V(R.right i))
    {L M : List V} (houter : S.Ω.IsClockwiseSeq (L ++ M))
    (houterBar : {v | v ∈ L ++ M} = S.Ω.bar) (hL : {v | v ∈ L} = R.roots i)
    (hcap : C.Ω.IsClockwiseSeq (L ++ [z])) (hcapBar : {v | v ∈ L ++ [z]} = C.Ω.bar) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      V(W.G).ncard < V(S.G).ncard := by
  classical
  have hAB : Disjoint V(R.left i) V(R.right i) := disjoint_iff_inter_eq_empty.mpr hi
  have hD : V(D) = V(S.G) \ V(R.left i) := by rw [hDv, sdiff_eq_left.mpr hAB]
  have hroots := roots_eq_boundary_of_empty_interface R i hTG hΩ hi
  have hM : {v | v ∈ M} = S.Ω.bar ∩ V(D) := by
    ext v
    constructor
    · intro hv
      have hb : v ∈ S.Ω.bar := houterBar ▸ List.mem_append_right L hv
      refine ⟨hb, hD.symm ▸ ⟨S.bar_subset hb, fun h => ?_⟩⟩
      have hvL : v ∈ {w | w ∈ L} := hL.symm ▸ hroots.symm ▸ (show v ∈ V(R.left i) ∩ S.Ω.bar from ⟨h, hb⟩)
      exact (List.nodup_append.mp houter.1).2.2 v hvL v hv rfl
    · rintro ⟨hvΩ, hvD⟩
      have hv : v ∈ {w | w ∈ L ++ M} := houterBar.symm ▸ hvΩ
      exact (List.mem_append.mp hv).resolve_left fun h =>
        (show v ∈ V(S.G) \ V(R.left i) from hD ▸ hvD).2
          (show v ∈ V(R.left i) ∩ S.Ω.bar from hroots ▸ (hL ▸ (show v ∈ {w | w ∈ L} from h) : v ∈ R.roots i)).1
  have hdis : Disjoint V(C.G) {v | v ∈ M} := by
    refine Set.disjoint_left.mpr fun v hvC hvM => ?_
    have hm : v ∈ S.Ω.bar ∩ V(D) := hM ▸ hvM
    have he : v = z := mem_singleton_iff.mp (hI ▸ (show v ∈ V(C.G) ∩ V(D) from ⟨hvC, hm.2⟩))
    exact hzΩ (he ▸ hm.1)
  obtain ⟨a, P, _, ha, hP, hPΩ, hPint, _, _⟩ := R.spoke_and_interface_linkage i hTG hΩ hz
  have haΩ := hΩ.bar_subset (R.roots_boundary i ha)
  have hzD := (show z ∈ V(C.G) ∩ V(D) from hI.symm ▸ mem_singleton z).2
  have hPa : V(P) ∩ S.Ω.bar = {a} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hP.right_mem, haΩ⟩)
    rintro v ⟨hvP, hvΩ⟩
    exact Or.resolve_left (hPΩ ⟨hvP, hvΩ⟩) (fun h => hzΩ (h ▸ hvΩ))
  have hPD : V(P) ∩ V(D) = {z} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hP.left_mem, hzD⟩)
    rintro v ⟨hvP, hvD⟩
    by_contra hne
    exact (show v ∈ V(S.G) \ (V(R.left i) \ V(R.right i)) from hDv ▸ hvD).2 (hPint ⟨hvP, hne⟩)
  let f (v : V) := if v = z then a else v
  let F (v : V) := if h : v ∈ S.Ω.bar then walkSubgraph (GraphWalk.nil (S.bar_subset h)) else P
  let Y := V(D) ∩ (V(C.G) ∪ S.Ω.bar)
  have sing (v : V) (hv : v ∈ S.Ω.bar) : V(F v) = {v} := by
    simp [F, hv, vertexSet_walkSubgraph, GraphWalk.support]
  have info (v : V) (hv : v ∈ Y) : f v ∈ S.Ω.bar ∧ IsGraphPathWithEnds S.G (F v) v (f v) ∧
      V(F v) ∩ V(D) = {v} ∧ V(F v) ∩ S.Ω.bar = {f v} := by
    rcases hv.2 with hvC | hvB
    · have he : v = z := mem_singleton_iff.mp (hI ▸ (show v ∈ V(C.G) ∩ V(D) from ⟨hvC, hv.1⟩))
      subst v
      simpa [F, f, hzΩ] using ⟨haΩ, hP, hPD, hPa⟩
    · have hfv : f v = v := ite_eq_right (show v ≠ z from fun h => hzΩ (h ▸ hvB))
      rw [hfv]
      refine ⟨hvB, ?_, ?_, ?_⟩
      · simpa only [F, dite_eq_left hvB] using
          (isGraphPathWithEnds_walkSubgraph (W := GraphWalk.nil (S.bar_subset hvB)) (List.nodup_singleton v))
      · rw [sing v hvB]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr hv.1)
      · rw [sing v hvB]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr hvB)
  have hFdis : Y.Pairwise fun v w => Disjoint V(F v) V(F w) := by
    have step {v w : V} (hv : v ∈ Y) (hw : w ∈ Y) (hne : v ≠ w) (hvb : v ∈ S.Ω.bar) :
        Disjoint V(F v) V(F w) := by
      rw [sing v hvb, disjoint_singleton_left]
      exact fun hvw => hne (mem_singleton_iff.mp ((info w hw).2.2.1 ▸ ⟨hvw, hv.1⟩))
    intro v hv w hw hne
    rcases hv.2 with hvC | hvB
    · rcases hw.2 with hwC | hwB
      · exact (hne ((mem_singleton_iff.mp (hI ▸ (show v ∈ V(C.G) ∩ V(D) from ⟨hvC, hv.1⟩))).trans
          (mem_singleton_iff.mp (hI ▸ (show w ∈ V(C.G) ∩ V(D) from ⟨hwC, hw.1⟩))).symm)).elim
      · exact (step hw hv hne.symm hwB).symm
    · exact step hv hw hne hvB
  have hproper : (V(C.G) \ V(D)).Nonempty := by
    obtain ⟨F, a, _, hF, hFA, hFB⟩ := R.interior_bump i
    exact ⟨a, hstrict.symm ▸ ⟨hFA.vertexSet_mono hF.1.1.left_mem,
      Set.disjoint_left.mp hFB hF.1.1.left_mem⟩⟩
  obtain ⟨W, N, ht, hl, _, hlt⟩ := exists_strictly_smaller_ordered_truncation_of_split_rural_cap
    hs hr hproper houter houterBar (K := [z]) (by simpa using hcap) (by simpa using hcapBar)
    (by simpa using hI.symm) hM hdis info hFdis
    (by simpa [f] using List.singleton_sublist.mpr (show a ∈ {v | v ∈ L} from hL.symm ▸ ha))
  exact ⟨W, N, ht, hl, hlt⟩

private theorem linked_order_on_common_marks {A U : Society V E}
    (hl : HasOrderedTruncationLinkage U A) (hb : A.Ω.bar ⊆ U.Ω.bar)
    {L : List V} (hL : ∀ v ∈ L, v ∈ A.Ω.bar) :
    A.Ω.IsClockwiseSeq L ↔ U.Ω.IsClockwiseSeq L := by
  obtain ⟨f, P, hp, _, ho⟩ := hl
  have hfix (v : V) (hv : v ∈ L) : f v = v := by
    have info := hp v (hL v hv)
    exact (mem_singleton_iff.mp (info.2.2.2 ▸
      (show v ∈ V(P v) ∩ U.Ω.bar from ⟨info.2.1.left_mem, hb (hL v hv)⟩))).symm
  simpa only [show L.map f = L from (List.map_congr_left hfix).trans (List.map_id L)] using ho L hL

/-- An empty-interface cap with a sole attachment either remains rural with the
attachment on its boundary or contains a bracketed spoke and bump. -/
theorem OrderedMinimumBumpRegions.rural_augmented_cap_or_vane_of_empty_interface {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) {U : Society V E} {Z : Set V} {z : V}
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hz : z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (ha : regionInteriorAttachments S (R.left i) (R.right i) Z ⊆ {z})
    (hi : V(R.left i) ∩ V(R.right i) = ∅)
    (hUG : U.G = deleteVertices S.G (Z \ {z})) (hUΩ : U.Ω.bar = insert z T.Ω.bar)
    (hnc : ¬ ∃ P Q, (U.deleteBarVertex z).IsCross P Q)
    {L : List V} (hL : {v | v ∈ L} = R.roots i)
    (hcut : U.Ω.IsClockwiseSeq (z :: L)) :
    (∃ (C : Society V E) (D : Graph V E), IsGraphSeparation S.G C.G D ∧
      C.IsRuralSociety ∧ V(C.G) = insert z V(R.left i) ∧
      V(D) = V(S.G) \ (V(R.left i) \ V(R.right i)) ∧ V(C.G) ∩ V(D) = {z} ∧
      V(C.G) \ V(D) = V(R.left i) \ V(R.right i) ∧ R.left i ≤ C.G ∧
      C.Ω.IsClockwiseSeq (z :: L) ∧ {v | v ∈ z :: L} = C.Ω.bar) ∨
    ∃ (a c b : Fin L.length) (P Q : Graph V E),
      a < c ∧ c < b ∧ IsBump S P (L.get a) (L.get b) ∧ z ∉ V(P) ∧
      IsGraphPathWithEnds S.G Q z (L.get c) ∧ (L.get c) ≠ z ∧
      V(Q) ∩ S.Ω.bar ⊆ {z, L.get c} ∧ Disjoint V(P) V(Q) ∧
      (V(P) ∪ V(Q)) \ {z} ⊆ V(R.left i) \ V(R.right i) := by
  obtain ⟨C, D, hCD, hCv, hDv, hI, hstrict, hCΩ, hcC, hCU, hlink, hLC, _⟩ :=
    R.exists_linked_single_attachment_cap i hc hZ hz.1 hTG hΩ ha hUG hUΩ
  have hroots := roots_eq_boundary_of_empty_interface R i hTG hΩ hi
  have hfront : V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar) = R.roots i := by
    rw [inter_union_distrib_left, hi, empty_union]
    apply subset_antisymm
    · exact fun v hv => hroots.symm ▸ (show v ∈ V(R.left i) ∩ S.Ω.bar from ⟨hv.1, hΩ.bar_subset hv.2⟩)
    · exact fun _ hv => ⟨R.roots_left i hv, R.roots_boundary i hv⟩
  have hb : C.Ω.bar = {v | v ∈ z :: L} := by
    rw [hCΩ, hfront, ← hL]
    ext v
    exact List.mem_cons.symm
  have hcbar : C.Ω.bar ⊆ U.Ω.bar := by
    rw [hCΩ, hfront, hUΩ]
    exact insert_subset_insert (R.roots_boundary i)
  have hclock : C.Ω.IsClockwiseSeq (z :: L) :=
    (linked_order_on_common_marks hlink hcbar (fun _ h => hb.symm ▸ h)).mpr hcut
  have hbar : V(C.G) ∩ S.Ω.bar ⊆ C.Ω.bar := by
    rintro v ⟨hvC, hvΩ⟩
    rw [hCΩ, hfront]
    rcases mem_insert_iff.mp (show v ∈ insert z V(R.left i) from hCv ▸ hvC) with he | hv
    · exact Or.inl he
    · exact Or.inr (hroots.symm ▸ (show v ∈ V(R.left i) ∩ S.Ω.bar from ⟨hv, hvΩ⟩))
  by_cases hcross : ∃ P Q, C.IsCross P Q
  · right
    have hncC : ¬ ∃ P Q, (C.deleteBarVertex z).IsCross P Q := by
      rintro ⟨P, Q, h⟩
      obtain ⟨⟨hd, a, b, c, d, hP, hQ, ho⟩, havo⟩ := isCross_deleteBarVertex_iff.mp h
      have lift {P : Graph V E} {a b : V} (hp : C.IsOmegaPathWithEnds P a b) :
          U.IsOmegaPathWithEnds P a b :=
        ⟨hp.1.mono hCU, hp.2.1, hcbar hp.2.2.1, hcbar hp.2.2.2⟩
      have horder : U.Ω.Crosses a b c d := by
        rcases ho with ho | ho
        · exact Or.inl ((linked_order_on_common_marks hlink hcbar ho.2.1).mp ho)
        · exact Or.inr ((linked_order_on_common_marks hlink hcbar ho.2.1).mp ho)
      exact hnc ⟨P, Q, isCross_deleteBarVertex_iff.mpr ⟨⟨hd, a, b, c, d, lift hP, lift hQ, horder⟩, havo⟩⟩
    let v : Fin (L.length + 1) → V := Fin.cons z L.get
    have hv : List.ofFn v = z :: L := by
      rw [List.ofFn_succ]
      exact congrArg (z :: ·) (List.ofFn_get L)
    have hvr : range v = C.Ω.bar := by
      rw [hb, ← hv]
      ext w
      exact List.mem_ofFn.symm
    obtain ⟨a, c, b, P, Q, hac, hcb, hp, hq, hqb, hd⟩ :=
      bracketed_spoke_of_cross_at_boundary_cut (hv.symm ▸ hclock) hvr hncC hcross
    have hPz : z ∉ V(P) := fun h => Set.disjoint_left.mp hd h hq.left_mem
    have ha : a ≠ 0 := fun he => hPz (show v 0 ∈ V(P) from he ▸ hp.1.1.left_mem)
    have hcp : c ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt hac)
    have hb' : b ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt hcb)
    let ia := a.pred ha
    let ic := c.pred hcp
    let ib := b.pred hb'
    have hsa : ia.succ = a := Fin.succ_pred _ _
    have hsc : ic.succ = c := Fin.succ_pred _ _
    have hsb : ib.succ = b := Fin.succ_pred _ _
    have hva : v a = L.get ia := by rw [← hsa]; rfl
    have hvc : v c = L.get ic := by rw [← hsc]; rfl
    have hvb : v b = L.get ib := by rw [← hsb]; rfl
    have hfoot (j : Fin L.length) := hΩ.bar_subset (R.roots_boundary i
      (hL ▸ (show L.get j ∈ {w | w ∈ L} from List.get_mem _ _)))
    have hQfoot (j : Fin L.length) : L.get j ∈ S.Ω.bar \ Z := by
      have h := R.roots_boundary i (hL ▸ (show L.get j ∈ {w | w ∈ L} from List.get_mem _ _))
      exact (show L.get j ∈ S.Ω.bar ∩ Zᶜ from hΩ.1 ▸ h)
    rw [hva, hvb] at hp
    rw [hvc] at hq hqb
    refine ⟨ia, ic, ib, P, Q, ?_, ?_,
      ⟨⟨hp.1.1.mono hCD.1, hp.1.2.1, hfoot ia, hfoot ib⟩,
        fun w hw => hp.2 ⟨hw.1, hbar ⟨hp.1.1.le.vertexSet_mono hw.1, hw.2⟩⟩⟩,
      hPz, hq.mono hCD.1, fun he => (hQfoot ic).2 (he.symm ▸ hz.1),
      fun w hw => hqb ⟨hw.1, hbar ⟨hq.le.vertexSet_mono hw.1, hw.2⟩⟩, hd, ?_⟩
    · exact Fin.succ_lt_succ_iff.mp (hsa.symm ▸ hsc.symm ▸ hac)
    · exact Fin.succ_lt_succ_iff.mp (hsc.symm ▸ hsb.symm ▸ hcb)
    · rintro w ⟨hw, hwz⟩
      have hwC : w ∈ V(C.G) := hw.elim (fun h => hp.1.1.le.vertexSet_mono h) (fun h => hq.le.vertexSet_mono h)
      have hwA := (mem_insert_iff.mp (show w ∈ insert z V(R.left i) from hCv ▸ hwC)).resolve_left hwz
      exact ⟨hwA, Set.disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr hi) hwA⟩
  · exact Or.inl ⟨C, D, hCD, rural_of_no_cross (fun j hj => hcC j (by omega)) hcross,
      hCv, hDv, by simpa [hi] using hI, hstrict, hLC, hclock, hb.symm⟩

/-- An interior sole attachment with empty old interface either admits
strict descent or supplies a clean vane wholly owned by its cap. -/
theorem OrderedMinimumBumpRegions.strict_truncation_or_vane_of_empty_interface {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) {U : Society V E} {Z : Set V} {z : V}
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hz : z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (hzΩ : z ∉ S.Ω.bar) (ha : regionInteriorAttachments S (R.left i) (R.right i) Z ⊆ {z})
    (hi : V(R.left i) ∩ V(R.right i) = ∅)
    (hUG : U.G = deleteVertices S.G (Z \ {z})) (hUΩ : U.Ω.bar = insert z T.Ω.bar)
    (hnc : ¬ ∃ P Q, (U.deleteBarVertex z).IsCross P Q)
    {L M : List V} (houter : S.Ω.IsClockwiseSeq (L ++ M))
    (houterBar : {v | v ∈ L ++ M} = S.Ω.bar) (hL : {v | v ∈ L} = R.roots i)
    (hcut : U.Ω.IsClockwiseSeq (z :: L)) :
    (∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧ V(W.G).ncard < V(S.G).ncard) ∨
    ∃ (a c b : Fin L.length) (P Q : Graph V E),
      a < c ∧ c < b ∧ IsBump S P (L.get a) (L.get b) ∧ z ∉ V(P) ∧
      IsGraphPathWithEnds S.G Q z (L.get c) ∧ (L.get c) ≠ z ∧
      V(Q) ∩ S.Ω.bar ⊆ {z, L.get c} ∧ Disjoint V(P) V(Q) ∧
      (V(P) ∪ V(Q)) \ {z} ⊆ V(R.left i) \ V(R.right i) := by
  rcases R.rural_augmented_cap_or_vane_of_empty_interface i hc hZ hTG hΩ hz ha hi hUG hUΩ hnc hL hcut with
    h | h
  · obtain ⟨C, D, hs, hr, _, hDv, hI, hstrict, _, hclock, hCbar⟩ := h
    have hLZ : C.Ω.IsClockwiseSeq (L ++ [z]) := (show C.Ω.IsClockwiseSeq ([z] ++ L) from hclock).append_comm
    have hLZbar : {v | v ∈ L ++ [z]} = C.Ω.bar := by
      rw [← hCbar]
      ext w
      simp [or_comm]
    exact Or.inl (R.strict_truncation_of_rural_augmented_empty_interface i hTG hΩ hz hzΩ hi hs hr hDv
      hI hstrict houter houterBar hL hLZ hLZbar)
  · exact Or.inr h

private theorem exists_mark_between_neighbours {m n : ℕ} (hm : 0 < m)
    (p : Fin (m + 1) ↪o Fin n) (hp₀ : (p 0).val = 0) (hp₁ : (p (Fin.last m)).val + 1 = n)
    (D : Finset (Fin n))
    (hgap : ∀ i : Fin m, ∃ j ∈ D, j ∉ Icc (p i.castSucc) (p i.succ)) :
    ∃ (i : Fin (m + 1)) (j k : Fin n), j ∈ D ∧ k ∈ D ∧ j < p i ∧ p i < k := by
  classical
  obtain ⟨j, hj, _⟩ := hgap ⟨0, hm⟩
  let j₀ := D.min' ⟨j, hj⟩
  have hj₀ : j₀ ∈ D := Finset.min'_mem _ _
  let K := (Finset.univ : Finset (Fin (m + 1))).filter fun i => p i ≤ j₀
  have hK : K.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change (p 0).val ≤ j₀.val
    omega⟩⟩
  let i := K.max' hK
  have hi := (Finset.mem_filter.mp (Finset.max'_mem K hK)).2
  have hi' : i.val < m := by
    by_contra! hn
    have he : i = Fin.last m := Fin.ext (by have := i.isLt; simpa using (show i.val = m by omega))
    have hlast : ∀ k : Fin n, k ≤ p (Fin.last m) := fun k => by
      change k.val ≤ (p (Fin.last m)).val
      have := k.isLt
      omega
    let a : Fin m := ⟨m - 1, by omega⟩
    have ha : a.succ = Fin.last m := Fin.ext (by dsimp [a]; omega)
    obtain ⟨k, hk, hkgap⟩ := hgap a
    exact hkgap ⟨(p.monotone (Fin.le_last _)).trans
      ((he ▸ hi : p (Fin.last m) ≤ j₀).trans (Finset.min'_le _ _ hk)), ha.symm ▸ hlast k⟩
  let a : Fin m := ⟨i.val, hi'⟩
  have hcast : a.castSucc = i := Fin.ext rfl
  have hstep : j₀ < p a.succ := by
    by_contra! h
    have hh : a.succ ≤ i := Finset.le_max' K _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    change i.val + 1 ≤ i.val at hh
    omega
  obtain ⟨k, hk, hkgap⟩ := hgap a
  refine ⟨a.succ, j₀, k, hj₀, hk, hstep, lt_of_not_ge fun h => hkgap ⟨?_, h⟩⟩
  exact (hcast.symm ▸ hi : p a.castSucc ≤ j₀).trans (Finset.min'_le _ _ hk)

/-- When the hub has perimeter neighbours on opposite sides of a marked
interface vertex, they give two possible spokes avoiding that longitude.
Each spoke ends at its first outer root, which is still on the chosen side. -/
theorem two_sided_spokes_of_perimeter_neighbours {A : Graph V E} (hA : A ≤ S.G)
    {x y z : V} (hz : z ∉ V(A)) {W : GraphWalk A x y} (hW : W.IsSimple)
    {m : ℕ} (hm : 0 < m) (p : Fin (m + 1) ↪o Fin W.support.length)
    (hp₀ : (p 0).val = 0) (hp₁ : (p (Fin.last m)).val + 1 = W.support.length)
    (u : Fin (m + 1) → V) (L : Fin (m + 1) → Graph V E)
    (hL : ∀ i, IsGraphPathWithEnds A (L i) (W.support.get (p i)) (u i) ∧ u i ∈ S.Ω.bar ∧
      V(L i) ∩ V(walkSubgraph W) = {W.support.get (p i)} ∧ V(L i) ∩ S.Ω.bar ⊆ {u i})
    (hLd : Pairwise fun i j => Disjoint V(L i) V(L j))
    (hbar : ∀ v ∈ V(walkSubgraph W) ∩ S.Ω.bar, ∃ i, W.support.get (p i) = v ∧ u i = v)
    (hgap : ∀ i : Fin m, ∃ j : Fin W.support.length,
      S.G.Adj z (W.support.get j) ∧ j ∉ Icc (p i.castSucc) (p i.succ)) :
    ∃ k : Fin (m + 1), ∀ right : Bool, ∃ i : Fin (m + 1), (if right then k < i else i < k) ∧
      ∃ Q, u i ≠ z ∧ IsGraphPathWithEnds S.G Q z (u i) ∧
        V(Q) ∩ S.Ω.bar ⊆ {z, u i} ∧ V(Q) \ {z} ⊆ V(A) ∧ Disjoint V(Q) V(L k) := by
  classical
  let D := (Finset.univ : Finset (Fin W.support.length)).filter fun j => S.G.Adj z (W.support.get j)
  have hD {j : Fin W.support.length} : j ∈ D ↔ S.G.Adj z (W.support.get j) := by simp [D]
  obtain ⟨k, a, b, ha, hb, hak, hkb⟩ := exists_mark_between_neighbours hm p hp₀ hp₁ D
    (fun i => by
      obtain ⟨j, hj, h⟩ := hgap i
      exact ⟨j, hD.mpr hj, h⟩)
  refine ⟨k, fun right => ?_⟩
  let i := if right then Fin.last m else 0
  let j := if right then b else a
  let side (r : Fin W.support.length) : Prop := if right then p k < r else r < p k
  have hji : side j := by cases right <;> simpa [j, side] using (show _ from by first | exact hak | exact hkb)
  have hpi : side (p i) := by
    cases right
    · have h : p 0 ≤ a := by change (p 0).val ≤ a.val; omega
      simpa [i, side] using h.trans_lt hak
    · have h : b ≤ p (Fin.last m) := by
        change b.val ≤ (p (Fin.last m)).val
        have := b.isLt
        omega
      simpa [i, side] using hkb.trans_le h
  have hji' : S.G.Adj z (W.support.get j) := by
    cases right
    · exact hD.mp ha
    · exact hD.mp hb
  have hi : i ≠ k := by
    rintro rfl
    cases right <;> simp [side] at hpi
  have piece : ∃ B ≤ walkSubgraph W,
      IsGraphPathWithEnds A B (W.support.get j) (W.support.get (p i)) ∧
      ∀ v ∈ V(B), ∃ r, side r ∧ W.support.get r = v := by
    by_cases h : j ≤ p i
    · obtain ⟨B, hB, hpath, hV⟩ :=
        exists_subpath_of_support_indices hW (show j.val ≤ (p i).val from h) (p i).isLt
      refine ⟨B, hB, hpath, fun v hv => ?_⟩
      obtain ⟨r, hr, hjr, hri, he⟩ := hV ▸ hv
      refine ⟨⟨r, hr⟩, ?_, he⟩
      cases right
      · exact (show (⟨r, hr⟩ : Fin W.support.length) ≤ p i from hri).trans_lt hpi
      · exact hji.trans_le (show j ≤ (⟨r, hr⟩ : Fin W.support.length) from hjr)
    · have h' : p i ≤ j := le_of_not_ge h
      obtain ⟨B, hB, hpath, hV⟩ :=
        exists_subpath_of_support_indices hW (show (p i).val ≤ j.val from h') j.isLt
      refine ⟨B, hB, hpath.symm, fun v hv => ?_⟩
      obtain ⟨r, hr, hir, hrj, he⟩ := hV ▸ hv
      refine ⟨⟨r, hr⟩, ?_, he⟩
      cases right
      · exact (show (⟨r, hr⟩ : Fin W.support.length) ≤ j from hrj).trans_lt hji
      · exact hpi.trans_le (show p i ≤ (⟨r, hr⟩ : Fin W.support.length) from hir)
  obtain ⟨B, hB, hBpath, hBv⟩ := piece
  have hBL : V(B) ∩ V(L i) = {W.support.get (p i)} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hBpath.right_mem, (hL i).1.left_mem⟩)
    rintro v ⟨hvB, hvL⟩
    exact (hL i).2.2.1 ▸ ⟨hvL, hB.vertexSet_mono hvB⟩
  let C := subgraphUnion A B (L i)
  have hC : IsGraphPathWithEnds A C (W.support.get j) (u i) :=
    hBpath.subgraphUnion (hL i).1 hBL
  have hCV : V(C) = V(B) ∪ V(L i) := vertexSet_subgraphUnion _ _ _
  obtain ⟨e, he⟩ := hji'
  have hzj : z ≠ W.support.get j := fun h => hz (h.symm ▸ hC.le.vertexSet_mono hC.left_mem)
  let F := singleEdgeSubgraph S.G e
  have hF : IsGraphPathWithEnds S.G F z (W.support.get j) :=
    (isGraphPathWithEnds_singleEdgeSubgraph hzj he).mono (singleEdgeSubgraph_le _ _)
  have hFV : V(F) = {z, W.support.get j} := vertexSet_singleEdgeSubgraph_eq_pair he
  have hFC : V(F) ∩ V(C) = {W.support.get j} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hF.right_mem, hC.left_mem⟩)
    rintro v ⟨hvF, hvC⟩
    rcases (hFV ▸ hvF : v ∈ ({z, W.support.get j} : Set V)) with rfl | rfl
    · exact (hz (hC.le.vertexSet_mono hvC)).elim
    · exact mem_singleton _
  let G := subgraphUnion S.G F C
  have hG := hF.subgraphUnion (hC.mono hA) hFC
  have hGV : V(G) = {z} ∪ V(C) := by
    change V(subgraphUnion S.G F C) = _
    rw [vertexSet_subgraphUnion, hFV, ← singleton_union, union_assoc,
      union_eq_right.mpr (singleton_subset_iff.mpr hC.left_mem)]
  have huiz : u i ≠ z := fun h => hz (h ▸ hC.le.vertexSet_mono hC.right_mem)
  obtain ⟨v, hv, Q, hQG, hQ, hQbar, _⟩ := hG.exists_first_hit
    (show (V(G) ∩ (S.Ω.bar \ {z})).Nonempty from
      ⟨u i, hG.right_mem, (hL i).2.1, huiz⟩)
  have vC : v ∈ V(C) := ((hGV ▸ hv.1) : v ∈ {z} ∪ V(C)).resolve_left hv.2.2
  have foot : ∃ a, side (p a) ∧ u a = v := by
    rcases (hCV ▸ vC : v ∈ V(B) ∪ V(L i)) with hvB | hvL
    · obtain ⟨r, hr, he⟩ := hBv v hvB
      obtain ⟨a, ha, hu⟩ := hbar v ⟨hB.vertexSet_mono hvB, hv.2.1⟩
      have hr' : p a = r := hW.get_inj_iff.mp (ha.trans he.symm)
      exact ⟨a, hr'.symm ▸ hr, hu⟩
    · exact ⟨i, hpi, (mem_singleton_iff.mp ((hL i).2.2.2 ⟨hvL, hv.2.1⟩)).symm⟩
  obtain ⟨a, ha, rfl⟩ := foot
  refine ⟨a, ?_, Q, hv.2.2, hQ.mono hG.le, ?_, ?_, ?_⟩
  · cases right
    · exact p.lt_iff_lt.mp ha
    · exact p.lt_iff_lt.mp ha
  · rintro v ⟨hvQ, hvbar⟩
    by_cases hz' : v = z
    · exact Or.inl hz'
    · exact Or.inr (mem_singleton_iff.mp (hQbar ▸ ⟨hvQ, hvbar, hz'⟩))
  · exact fun v hv => hC.le.vertexSet_mono ((hGV ▸ hQG.vertexSet_mono hv.1 :
      v ∈ {z} ∪ V(C)).resolve_left hv.2)
  · refine Set.disjoint_left.mpr fun v hv hLk => ?_
    rcases (hGV ▸ hQG.vertexSet_mono hv : v ∈ {z} ∪ V(C)) with rfl | hvC
    · exact hz ((hL k).1.le.vertexSet_mono hLk)
    rcases (hCV ▸ hvC : v ∈ V(B) ∪ V(L i)) with hvB | hvL
    · obtain ⟨r, hr, hr'⟩ := hBv v hvB
      have he : v = W.support.get (p k) :=
        mem_singleton_iff.mp ((hL k).2.2.1 ▸ ⟨hLk, hB.vertexSet_mono hvB⟩)
      have he' : r = p k := hW.get_inj_iff.mp (hr'.trans he)
      cases right <;> simp [side, he'] at hr
    · exact Set.disjoint_left.mp (hLd hi) hvL hLk

private theorem OrderedMinimumBumpRegions.roots_nonempty {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) : (R.roots i).Nonempty := by
  obtain ⟨P, a, _, hP, _, hd⟩ := R.interior_bump i
  exact ⟨a, by
    by_contra ha
    exact Set.disjoint_left.mp hd hP.1.1.left_mem (R.complement_right i ⟨hP.1.2.2.1, ha⟩)⟩

theorem OrderedMinimumBumpRegions.disjoint_roots {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) :
    Pairwise fun i j => Disjoint (R.roots i) (R.roots j) := by
  classical
  choose a ha using R.roots_nonempty
  intro i j hij
  refine Set.disjoint_left.mpr fun v hi hj => ?_
  let f := Function.update (Function.update a i v) j v
  have hf (l : Fin r) : f l ∈ R.roots l := by
    by_cases hlj : l = j
    · subst l
      simpa [f] using hj
    by_cases hli : l = i
    · subst l
      simpa [f, Function.update_of_ne hlj] using hi
    · simpa [f, Function.update_of_ne hlj, Function.update_of_ne hli] using ha l
  have he : f i = f j := by simp [f, Function.update_of_ne hij]
  exact hij (List.nodup_ofFn.mp (R.clockwise f hf).1 he)

/-- At most one root interval straddles the cut of the linear enumeration,
and at most one further interval needs to be discarded per deleted
vertex. The resulting root sets are entire intervals of the original
boundary. -/
theorem OrderedMinimumBumpRegions.select_full_boundary_intervals {k r m n : ℕ}
    (R : OrderedMinimumBumpRegions T k r) {Z : Set V} (hZ : Z ⊆ V(S.G))
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) {t : Fin n → V}
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = S.Ω.bar)
    (hm : m + Z.ncard + 1 ≤ r) :
    ∃ (e : Fin m ↪o Fin r) (l u : Fin m → Fin n),
      (∀ i, l i ≤ u i ∧ R.roots (e i) = t '' Icc (l i) (u i)) ∧
      Pairwise fun i j => Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)) := by
  classical
  let Tidx := (Finset.univ : Finset (Fin n)).filter fun j => t j ∈ T.Ω.bar
  have hTidx {j : Fin n} : j ∈ Tidx ↔ t j ∈ T.Ω.bar := by simp [Tidx]
  have hTne : Tidx.Nonempty := by
    obtain ⟨v, hv⟩ := R.roots_nonempty ⟨0, by omega⟩
    obtain ⟨j, rfl⟩ := (hbar.symm ▸ hΩ.bar_subset (R.roots_boundary _ hv) : v ∈ range t)
    exact ⟨j, hTidx.mpr (R.roots_boundary _ hv)⟩
  let first := Tidx.min' hTne
  have hfirst : t first ∈ T.Ω.bar := hTidx.mp (Finset.min'_mem _ _)
  let I (i : Fin r) := (Finset.univ : Finset (Fin n)).filter fun j => t j ∈ R.roots i
  have hI {i : Fin r} {j : Fin n} : j ∈ I i ↔ t j ∈ R.roots i := by simp [I]
  have hne (i : Fin r) : (I i).Nonempty := by
    obtain ⟨v, hv⟩ := R.roots_nonempty i
    obtain ⟨j, rfl⟩ := (hbar.symm ▸ hΩ.bar_subset (R.roots_boundary i hv) : v ∈ range t)
    exact ⟨j, hI.mpr hv⟩
  let l (i : Fin r) := (I i).min' (hne i)
  let u (i : Fin r) := (I i).max' (hne i)
  have hl (i : Fin r) : t (l i) ∈ R.roots i := hI.mp (Finset.min'_mem _ _)
  have hu (i : Fin r) : t (u i) ∈ R.roots i := hI.mp (Finset.max'_mem _ _)
  have hlu (i : Fin r) : l i ≤ u i := Finset.min'_le _ _ (hI.mpr (hu i))
  have contents (i : Fin r) (hi : t first ∉ R.roots i) {j : Fin n}
      (hj : j ∈ Icc (l i) (u i)) (htj : t j ∈ T.Ω.bar) : t j ∈ R.roots i := by
    rcases hj.1.lt_or_eq with hlj | rfl
    · rcases hj.2.lt_or_eq with hju | rfl
      · by_contra hjX
        have hfl : first < l i := lt_of_le_of_ne
          (Finset.min'_le _ _ (hTidx.mpr (R.roots_boundary i (hl i)))) (fun he => hi (he ▸ hl i))
        let g : Fin 4 → Fin n := ![first, l i, j, u i]
        have hg : StrictMono g := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp_all [g] <;> order
        have hc : S.Ω.IsClockwiseSeq ([t first] ++ [t (l i), t j, t (u i)]) := by
          simpa [Function.comp_def, g, List.ofFn_succ] using clockwise_sublist_of_strictMono ht hg
        have hcr : S.Ω.Crosses (t (l i)) (t (u i)) (t j) (t first) := Or.inl hc.append_comm
        exact (R.roots_fence i).2.2.2.2 _ (hl i) _ (hu i) ((List.nodup_ofFn.mp ht.1).ne (hlj.trans hju).ne)
          _ ⟨htj, hjX⟩ _ ⟨hfirst, hi⟩ ((List.nodup_ofFn.mp ht.1).ne (hfl.trans hlj).ne.symm)
          (hΩ.crosses_iff.mpr ⟨R.roots_boundary i (hl i), R.roots_boundary i (hu i), htj, hfirst, hcr⟩)
      · exact hu i
    · exact hl i
  have separate {i j : Fin r} (hne : i ≠ j) (hi : t first ∉ R.roots i) (hj : t first ∉ R.roots j) :
      Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)) := by
    refine Set.disjoint_left.mpr fun v hv hv' => ?_
    rcases le_total (l i) (l j) with h | h
    · exact Set.disjoint_left.mp (R.disjoint_roots hne)
        (contents i hi ⟨h, hv'.1.trans hv.2⟩ (R.roots_boundary j (hl j))) (hl j)
    · exact Set.disjoint_left.mp (R.disjoint_roots hne) (hl i)
        (contents j hj ⟨h, hv.1.trans hv'.2⟩ (R.roots_boundary i (hl i)))
  let bad := (Finset.univ : Finset (Fin r)).filter fun i =>
    t first ∈ R.roots i ∨ ¬ Disjoint (t '' Icc (l i) (u i)) Z
  let D := Z ∪ {t first}
  have hD : D.Finite := (S.finite_V.subset hZ).union (finite_singleton _)
  have pick (i : bad) : ∃ v ∈ D,
      (v = t first ∧ t first ∈ R.roots i) ∨
      (v ∈ Z ∧ v ∈ t '' Icc (l i) (u i) ∧ t first ∉ R.roots i) := by
    by_cases hi : t first ∈ R.roots i
    · exact ⟨_, Or.inr rfl, Or.inl ⟨rfl, hi⟩⟩
    · obtain ⟨v, hv, hvZ⟩ := Set.not_disjoint_iff.mp ((Finset.mem_filter.mp i.2).2.resolve_left hi)
      exact ⟨v, Or.inl hvZ, Or.inr ⟨hvZ, hv, hi⟩⟩
  choose f hf hloc using pick
  have hfirstZ : t first ∉ Z := (hΩ.1 ▸ hfirst : t first ∈ S.Ω.bar ∩ Zᶜ).2
  have hfi : Function.Injective f := by
    intro i j he
    by_contra hij
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hj := hloc j
    rw [← he] at hj
    rcases hloc i with ⟨hi, hiX⟩ | ⟨hiZ, hi, hiX⟩ <;>
      rcases hj with ⟨hj, hjX⟩ | ⟨hjZ, hj, hjX⟩
    · exact Set.disjoint_left.mp (R.disjoint_roots hne) hiX hjX
    · exact hfirstZ (hi ▸ hjZ)
    · exact hfirstZ (hj ▸ hiZ)
    · obtain ⟨a, ha, ha'⟩ := hi
      obtain ⟨b, hb, hb'⟩ := hj
      exact Set.disjoint_left.mp (separate hne hiX hjX) ha ((List.nodup_ofFn.mp ht.1
        (ha'.trans hb'.symm)).symm ▸ hb)
  have hbad : bad.card ≤ Z.ncard + 1 := by
    have hcard := ncard_le_ncard (range_subset_iff.mpr hf) hD
    rw [ncard_range_of_injective hfi, Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
    exact hcard.trans ((ncard_union_le _ _).trans (by rw [ncard_singleton]))
  let good := (Finset.univ : Finset (Fin r)) \ bad
  have hgood : m ≤ good.card := by
    simp only [good, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  let e := good.orderEmbOfCardLe hgood
  have fgood (i : Fin m) : t first ∉ R.roots (e i) ∧ Disjoint (t '' Icc (l (e i)) (u (e i))) Z := by
    have h := (Finset.mem_sdiff.mp (good.orderEmbOfCardLe_mem hgood i)).2
    simpa [bad] using h
  refine ⟨e, l ∘ e, u ∘ e, fun i => ⟨hlu _, ?_⟩,
    fun i j h => separate (e.injective.ne h) (fgood i).1 (fgood j).1⟩
  ext v
  constructor
  · intro hv
    obtain ⟨j, rfl⟩ := (hbar.symm ▸ hΩ.bar_subset (R.roots_boundary (e i) hv) : v ∈ range t)
    exact ⟨j, ⟨Finset.min'_le _ _ (hI.mpr hv), Finset.le_max' _ _ (hI.mpr hv)⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    have hjZ : t j ∉ Z := fun h => Set.disjoint_left.mp (fgood i).2 ⟨j, hj, rfl⟩ h
    exact contents (e i) (fgood i).1 hj (hΩ.1.symm ▸ ⟨hbar ▸ mem_range_self j, hjZ⟩)

private theorem OrderedMinimumBumpRegions.path_to_left_root {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) {v : V} (hv : v ∈ V(R.left i)) :
    ∃ a ∈ R.roots i, ∃ P, IsGraphPathWithEnds T.G P v a ∧ V(P) ⊆ V(R.left i) := by
  by_cases hb : v ∈ V(R.right i)
  · let Ω := T.Ω.restrict (R.roots i) (R.roots_boundary i)
    have hΩ : Ω.bar = R.roots i := T.Ω.restrict_bar (R.roots_boundary i)
    let U : Society V E := ⟨T.G, Ω, T.finite_V, T.finite_E,
      hΩ.symm ▸ (R.roots_boundary i).trans T.bar_subset⟩
    obtain ⟨f, P, hP, _⟩ := exterior_linkage_of_minimum_separation (U := U)
      (IsGraphSeparation.symm (R.separation i)) (R.complement_right i) (R.roots_left i) hΩ.symm.subset
      (fun A B hAB hA hB => by
        rw [inter_comm V(R.right i), inter_comm V(A)]
        exact R.minimum i B A (IsGraphSeparation.symm hAB) hB hA)
    obtain ⟨hf, hp, hmeet⟩ := hP v ⟨hb, Or.inl hv⟩
    refine ⟨f v, hΩ ▸ hf, P v, hp, fun w hw => ?_⟩
    have hw' : w ∈ V(R.left i) ∪ V(R.right i) :=
      (R.separation i).2.2.1.symm ▸ hp.le.vertexSet_mono hw
    exact hw'.elim id fun h => (mem_singleton_iff.mp (hmeet ▸
      (show w ∈ V(P v) ∩ V(R.right i) from ⟨hw, h⟩))).symm ▸ hv
  · obtain ⟨a, ha, ⟨W⟩⟩ := R.reaches_root i v ⟨hv, hb⟩
    obtain ⟨P, hp, _, _⟩ := exists_isGraphPathWithEnds_of_walk W
    have h := induce_le (G := R.left i) (sdiff_subset : V(R.left i) \ V(R.right i) ⊆ V(R.left i))
    exact ⟨a, ha, P, hp.mono (h.trans (R.separation i).1), (hp.le.trans h).vertexSet_mono⟩

/-- A sufficiently large family of disjoint caps with interval roots has a
subfamily with separated full bag supports. -/
theorem OrderedMinimumBumpRegions.select_separated_left_supports {k r n d m : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (hG : T.G ≤ S.G)
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hdis : Pairwise fun i j => Disjoint V(R.left i) V(R.left j))
    (l u : Fin r → Fin n) (hroots : ∀ i, R.roots i = t '' Icc (l i) (u i))
    (hcount : (m - 1) * (2 * d + 1) < r) :
    ∃ e : Fin m → Fin r, Function.Injective e ∧ ∀ i j, i < j → ∀ a b : Fin n,
      (V(R.left (e i)) ∩ V(X a)).Nonempty → (V(R.left (e j)) ∩ V(X b)).Nonempty → a < b := by
  refine select_separated_rooted_supports ht hd (fun i => V(R.left i))
    (fun i => ((R.separation i).1.trans hG).vertexSet_mono)
    (fun i => (R.roots_nonempty i).mono (R.roots_left i)) hdis l u ?_ ?_ hcount
  · intro i j h
    exact Set.disjoint_left.mpr fun p hp hq => Set.disjoint_left.mp (R.disjoint_roots h)
      ((hroots i).symm ▸ mem_image_of_mem _ hp) ((hroots j).symm ▸ mem_image_of_mem _ hq)
  · intro i v hv
    obtain ⟨a, ha, P, hp, hPA⟩ := R.path_to_left_root i hv
    obtain ⟨j, hj, rfl⟩ := hroots i ▸ ha
    exact ⟨j, hj, P, hp.mono hG, hPA⟩

/-- A linear interval of the boundary enumeration gives a clockwise cap
block and its complement in the same cyclic order. -/
private theorem exists_clockwise_interval_lists {n : ℕ} {t : Fin n → V}
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = S.Ω.bar)
    {l u : Fin n} (hlu : l ≤ u) :
    ∃ L M : List V, S.Ω.IsClockwiseSeq (L ++ M) ∧ {v | v ∈ L ++ M} = S.Ω.bar ∧
      {v | v ∈ L} = t '' Icc l u ∧ L.Sublist (List.ofFn t) := by
  let B := List.ofFn t
  let L := (B.drop l.val).take (u.val + 1 - l.val)
  let A := B.take l.val
  let D := B.drop (u.val + 1)
  have hD : D = (B.drop l.val).drop (u.val + 1 - l.val) := by
    rw [List.drop_drop]
    exact congrArg (fun k => B.drop k) (by omega)
  have htail : L ++ D = B.drop l.val := by
    rw [hD]
    exact List.take_append_drop _ _
  have hwhole : A ++ (L ++ D) = B := by
    rw [htail]
    exact List.take_append_drop _ _
  refine ⟨L, D ++ A, ?_, ?_, ?_, (List.take_sublist _ _).trans (List.drop_sublist _ _)⟩
  · rw [← List.append_assoc]
    exact (show S.Ω.IsClockwiseSeq (A ++ (L ++ D)) from hwhole.symm ▸ ht).append_comm
  · rw [← hbar, ← show {v | v ∈ B} = range t by ext v; exact List.mem_ofFn]
    rw [← hwhole]
    ext v
    simp only [List.mem_append, mem_ofPred_eq]
    tauto
  · ext v
    have hlen : L.length = u.val + 1 - l.val := by
      simp only [L, B, List.length_take, List.length_drop, List.length_ofFn]
      omega
    constructor
    · intro hv
      obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hv
      let k : Fin n := ⟨l.val + j, by omega⟩
      refine ⟨k, ⟨by change l.val ≤ l.val + j; omega, by change l.val + j ≤ u.val; omega⟩, ?_⟩
      simpa only [L, B, List.getElem_take, List.getElem_drop, List.getElem_ofFn, k] using he
    · rintro ⟨j, hj, rfl⟩
      have hlj : l.val ≤ j.val := hj.1
      have hju : j.val ≤ u.val := hj.2
      have hjL : j.val - l.val < L.length := by omega
      apply List.mem_iff_getElem.mpr
      refine ⟨j.val - l.val, hjL, ?_⟩
      simp only [L, B, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      apply congrArg t
      apply Fin.ext
      change l.val + (j.val - l.val) = j.val
      omega

/-- Among many unattached caps with no boundary marks on the interface,
one has a contiguous outer interval and can be removed. -/
theorem OrderedMinimumBumpRegions.strict_truncation_of_unattached_clean_interfaces
    {k r n : ℕ} (R : OrderedMinimumBumpRegions T k r)
    {Z : Set V} {t : Fin n → V}
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = S.Ω.bar)
    (ha : ∀ i, regionInteriorAttachments S (R.left i) (R.right i) Z = ∅)
    (hi : ∀ i, Disjoint (V(R.left i) ∩ V(R.right i)) S.Ω.bar)
    (hr : Z.ncard + 2 ≤ r) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      V(W.G).ncard < V(S.G).ncard := by
  obtain ⟨e, l, u, hI, _⟩ := R.select_full_boundary_intervals (m := 1) hZ hΩ ht hbar (by omega)
  obtain ⟨L, M, hLM, hb, hL, _⟩ := exists_clockwise_interval_lists ht hbar (hI 0).1
  have hne : L ++ M ≠ [] := by
    have ⟨a, ha⟩ := R.roots_nonempty (e 0)
    have h : a ∈ {v | v ∈ L} := hL.symm ▸ (hI 0).2 ▸ ha
    exact List.ne_nil_of_mem (List.mem_append_left M h)
  have hOrbit : S.Ω.IsOrbitList (L ++ M) := by
    refine ⟨hLM.1, hne, hb, fun j hj => ?_⟩
    have hv := hLM.2.1 _ (List.getElem_mem (show j < (L ++ M).length from by omega))
    have hstep : S.Ω.FirstHitIn S.Ω.bar (L ++ M)[j] (S.Ω (L ++ M)[j]) := by
      refine ⟨1, le_rfl, rfl, S.Ω.toFun_mem hv, ?_⟩
      intro m hm hm'
      omega
    exact hstep.unique (hb ▸ hLM.2.2 j hj)
  have hrts : {v | v ∈ L} = R.roots (e 0) := hL.trans (hI 0).2.symm
  obtain ⟨W, N, htr, hl, _, hlt⟩ :=
    R.strict_truncation_of_rural_cap_of_disjoint_interface (e 0) hc hZ hTG hΩ hnc (ha _) (hi _) hOrbit hrts
  exact ⟨W, N, htr, hl, hlt⟩

/-- Many empty-interface regions with the same sole interior attachment
give strict ordered-linked descent or an eighteen-vane windmill. -/
theorem OrderedMinimumBumpRegions.strict_truncation_or_windmill_of_empty_interfaces
    {k r n d : ℕ} (R : OrderedMinimumBumpRegions T k r)
    {Z : Set V} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hzΩ : z ∉ S.Ω.bar) (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (ha : ∀ i, regionInteriorAttachments S (R.left i) (R.right i) Z ⊆ {z})
    (hi : ∀ i, V(R.left i) ∩ V(R.right i) = ∅)
    (hr : (34 * d + 1) + Z.ncard + 1 ≤ r) :
    (∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧ V(W.G).ncard < V(S.G).ncard) ∨
    ∃ (a c b : Fin 18 → V) (P Q : Fin 18 → Graph V E), IsWindmill S z a c b P Q := by
  classical
  let m := 34 * d + 1
  obtain ⟨e, l, u, hI, _⟩ := R.select_full_boundary_intervals (m := m) hZ hΩ ht.clockwise_t ht.range_t hr
  have hzZ := (hz (e 0)).1
  let F := (List.ofFn t).filter fun v => decide (v ∈ T.Ω.bar)
  have memF (v : V) : v ∈ F ↔ v ∈ T.Ω.bar := by
    simp only [F, List.mem_filter, decide_eq_true_eq]
    refine and_iff_right_of_imp ?_
    intro hv
    have hv' : v ∈ range t := ht.range_t.symm ▸ hΩ.bar_subset hv
    exact List.mem_ofFn.mpr hv'
  have hF : T.Ω.IsClockwiseSeq (List.ofFn F.get) := by
    rw [List.ofFn_get]
    exact hΩ.isClockwiseSeq_iff.mpr ⟨fun v hv => (memF v).mp hv,
      ht.clockwise_t.sublist List.filter_sublist⟩
  have hFbar : range F.get = T.Ω.bar := by
    ext v
    exact List.mem_iff_get.symm.trans (memF v)
  obtain ⟨U, hUG, hUΩ, hUcw, _, hUnc⟩ :=
    exists_attachment_society_at_boundary_cut hF hFbar hTG hzZ (hZ hzZ) hnc
  have hUenum : U.Ω.IsClockwiseSeq (z :: F) := by
    simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_get] using hUcw
  by_cases hsmall : ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧ V(W.G).ncard < V(S.G).ncard
  · exact Or.inl hsmall
  right
  have vane (i : Fin m) : ∃ (a c b : Fin n) (P Q : Graph V E),
      a < c ∧ c < b ∧ IsBump S P (t a) (t b) ∧ z ∉ V(P) ∧
      IsGraphPathWithEnds S.G Q z (t c) ∧ t c ≠ z ∧ V(Q) ∩ S.Ω.bar ⊆ {z, t c} ∧ Disjoint V(P) V(Q) ∧
      (V(P) ∪ V(Q)) \ {z} ⊆ V(R.left (e i)) \ V(R.right (e i)) := by
    obtain ⟨L, M, hLM, hb, hL, hsub⟩ := exists_clockwise_interval_lists ht.clockwise_t ht.range_t (hI i).1
    have hLr : {v | v ∈ L} = R.roots (e i) := hL.trans (hI i).2.symm
    have hLF : L.Sublist F := by
      have hfil : L.filter (fun v => decide (v ∈ T.Ω.bar)) = L := List.filter_eq_self.mpr fun v hv =>
        decide_eq_true (R.roots_boundary (e i) (hLr ▸ (show v ∈ {w | w ∈ L} from hv)))
      simpa only [hfil] using hsub.filter (fun v => decide (v ∈ T.Ω.bar))
    obtain ⟨a, c, b, P, Q, hac, hcb, hP, hPz, hQ, hcq, hQbar, hPQ, hloc⟩ :=
      (R.strict_truncation_or_vane_of_empty_interface (e i) hc hZ hTG hΩ (hz (e i)) hzΩ
        (ha (e i)) (hi (e i)) hUG hUΩ hUnc hLM hb hLr
        (hUenum.sublist (hLF.cons_cons z))).resolve_left hsmall
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
    let g : Fin L.length ↪o Fin n := f.trans (Fin.castOrderIso (List.length_ofFn (f := t))).toOrderEmbedding
    have hg (j : Fin L.length) : t (g j) = L.get j := by
      calc
        t (g j) = (List.ofFn t).get (f j) := by
          rw [List.get_ofFn]
          exact congrArg t (Fin.ext rfl)
        _ = L.get j := (hf j).symm
    refine ⟨g a, g c, g b, P, Q, g.strictMono hac, g.strictMono hcb, ?_, hPz,
      ?_, ?_, ?_, hPQ, hloc⟩
    · simpa only [hg] using hP
    · simpa only [hg] using hQ
    · simpa only [hg] using hcq
    · simpa only [hg] using hQbar
  choose a c b P Q hac hcb hp hpz hq hcz hqb hPQ hloc using vane
  have hcap {i j : Fin m} (hne : i ≠ j) := R.disjoint_interiors (e.injective.ne hne)
  have hPs (i : Fin m) : V(P i) ⊆ V(R.left (e i)) \ V(R.right (e i)) := fun v hv =>
    hloc i ⟨Or.inl hv, fun he => hpz i (he ▸ hv)⟩
  have hQs (i : Fin m) : V(Q i) \ {z} ⊆ V(R.left (e i)) \ V(R.right (e i)) := fun v hv =>
    hloc i ⟨Or.inr hv.1, hv.2⟩
  have hPQs (i j : Fin m) : Disjoint V(P i) V(Q j) := by
    by_cases he : i = j
    · exact he ▸ hPQ i
    · refine Set.disjoint_left.mpr fun v hv hv' =>
        Set.disjoint_left.mp (hcap he) (hPs i hv) (hQs j ⟨hv', fun he' => hpz i (he' ▸ hv)⟩)
  obtain ⟨f, hf⟩ := windmill_of_disjoint_spokes_between_bump_ends ht hd (Nat.lt_succ_self _)
    a b c P Q (hZ hzZ) (fun i => ⟨hac i, hcb i⟩)
    (fun i => ⟨hp i, hpz i⟩) (fun i => ⟨hcz i, hq i, hqb i⟩) hPQs
    (fun i j hne => (hcap hne).mono (hQs i) (hQs j))
    (fun i j hne => (hcap hne).mono (hPs i) (hPs j))
  exact ⟨_, _, _, _, _, hf⟩

/-- Among enough caps with empty interfaces sharing a boundary attachment,
one has a rural augmentation in the original boundary order or the caps
supply an eighteen-vane windmill. -/
theorem OrderedMinimumBumpRegions.rural_augmented_cap_or_windmill_of_empty_interfaces
    {k r n d : ℕ} (R : OrderedMinimumBumpRegions T k r)
    {Z : Set V} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hzΩ : z ∈ S.Ω.bar) (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (ha : ∀ i, regionInteriorAttachments S (R.left i) (R.right i) Z ⊆ {z})
    (hi : ∀ i, V(R.left i) ∩ V(R.right i) = ∅)
    (hr : (34 * d + 1) + Z.ncard + 1 ≤ r) :
    (∃ (i : Fin r) (C : Society V E) (D : Graph V E) (L M : List V),
      IsGraphSeparation S.G C.G D ∧ C.IsRuralSociety ∧ V(C.G) = insert z V(R.left i) ∧
      V(D) = V(S.G) \ (V(R.left i) \ V(R.right i)) ∧ V(C.G) ∩ V(D) = {z} ∧
      V(C.G) \ V(D) = V(R.left i) \ V(R.right i) ∧ {v | v ∈ L} = R.roots i ∧
      C.Ω.IsClockwiseSeq (z :: L) ∧ S.Ω.IsClockwiseSeq (z :: L) ∧
      {v | v ∈ z :: L} = C.Ω.bar ∧ S.Ω.IsClockwiseSeq (L ++ M) ∧
      {v | v ∈ L ++ M} = S.Ω.bar ∧ S.Ω.IsRestriction V(C.G) C.Ω ∧ R.left i ≤ C.G) ∨
    ∃ (a c b : Fin 18 → V) (P Q : Fin 18 → Graph V E), IsWindmill S z a c b P Q := by
  classical
  let m := 34 * d + 1
  obtain ⟨e, l, u, hI, _⟩ := R.select_full_boundary_intervals (m := m) hZ hΩ ht.clockwise_t ht.range_t hr
  have hzZ := (hz (e 0)).1
  let F := (List.ofFn t).filter fun v => decide (v ∈ T.Ω.bar)
  have memF (v : V) : v ∈ F ↔ v ∈ T.Ω.bar := by
    simp only [F, List.mem_filter, decide_eq_true_eq]
    refine and_iff_right_of_imp ?_
    intro hv
    have hv' : v ∈ range t := ht.range_t.symm ▸ hΩ.bar_subset hv
    exact List.mem_ofFn.mpr hv'
  have hF : T.Ω.IsClockwiseSeq (List.ofFn F.get) := by
    rw [List.ofFn_get]
    exact hΩ.isClockwiseSeq_iff.mpr ⟨fun v hv => (memF v).mp hv,
      ht.clockwise_t.sublist List.filter_sublist⟩
  have hFbar : range F.get = T.Ω.bar := by
    ext v
    exact List.mem_iff_get.symm.trans (memF v)
  obtain ⟨U, hUG, hUΩ, hUcw, _, hUnc⟩ :=
    exists_attachment_society_at_boundary_cut hF hFbar hTG hzZ (hZ hzZ) hnc
  have hUenum : U.Ω.IsClockwiseSeq (z :: F) := by
    simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_get] using hUcw
  refine or_iff_not_imp_left.mpr ?_
  intro hnonrural
  have vane (i : Fin m) : ∃ (a c b : Fin n) (P Q : Graph V E),
      a < c ∧ c < b ∧ IsBump S P (t a) (t b) ∧ z ∉ V(P) ∧
      IsGraphPathWithEnds S.G Q z (t c) ∧ t c ≠ z ∧ V(Q) ∩ S.Ω.bar ⊆ {z, t c} ∧ Disjoint V(P) V(Q) ∧
      (V(P) ∪ V(Q)) \ {z} ⊆ V(R.left (e i)) \ V(R.right (e i)) := by
    obtain ⟨L, M, hLM, hb, hL, hsub⟩ := exists_clockwise_interval_lists ht.clockwise_t ht.range_t (hI i).1
    have hLr : {v | v ∈ L} = R.roots (e i) := hL.trans (hI i).2.symm
    have hLF : L.Sublist F := by
      have hfil : L.filter (fun v => decide (v ∈ T.Ω.bar)) = L := List.filter_eq_self.mpr fun v hv =>
        decide_eq_true (R.roots_boundary (e i) (hLr ▸ (show v ∈ {w | w ∈ L} from hv)))
      simpa only [hfil] using hsub.filter (fun v => decide (v ∈ T.Ω.bar))
    have hzM : z ∈ M := by
      have hzLM : z ∈ {v | v ∈ L ++ M} := hb.symm ▸ hzΩ
      refine (List.mem_append.mp hzLM).resolve_left ?_
      intro hzL
      have hr := R.roots_boundary (e i) (hLr ▸ (show z ∈ {v | v ∈ L} from hzL))
      exact ((show z ∈ S.Ω.bar ∩ Zᶜ from hΩ.1 ▸ hr).2) hzZ
    have hSorder : S.Ω.IsClockwiseSeq (z :: L) := by
      obtain ⟨A, B, hM⟩ := List.append_of_mem hzM
      rw [hM, ← List.append_assoc] at hLM
      apply hLM.append_comm.sublist
      simpa only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc] using ((List.Sublist.cons_cons z
        ((List.nil_sublist B).append ((List.Sublist.refl L).append (List.nil_sublist A)))))
    obtain ⟨a, c, b, P, Q, hac, hcb, hP, hPz, hQ, hcq, hQbar, hPQ, hloc⟩ :=
      (R.rural_augmented_cap_or_vane_of_empty_interface (e i) hc hZ hTG hΩ (hz (e i))
        (ha (e i)) (hi (e i)) hUG hUΩ hUnc hLr
        (hUenum.sublist (hLF.cons_cons z))).resolve_left (fun h => by
          obtain ⟨C, D, hsep, hr, hCv, hDv, hI, hstrict, hLC, hCorder, hCbar⟩ := h
          have hCvb : C.Ω.bar = S.Ω.bar ∩ V(C.G) := by
            rw [← hCbar, hCv]
            ext w
            have hroot := roots_eq_boundary_of_empty_interface R (e i) hTG hΩ (hi (e i))
            change (w ∈ z :: L) ↔ w ∈ S.Ω.bar ∩ insert z V(R.left (e i))
            simp only [List.mem_cons]
            constructor
            · rintro (rfl | hw)
              · exact ⟨hzΩ, mem_insert _ _⟩
              · have h' := hroot ▸ (hLr ▸ (show w ∈ {x | x ∈ L} from hw))
                exact ⟨h'.2, Or.inr h'.1⟩
            · rintro ⟨hwΩ, rfl | hwA⟩
              · exact Or.inl rfl
              · exact Or.inr (show w ∈ {x | x ∈ L} from
                  hLr.symm ▸ hroot.symm ▸ (show w ∈ V(R.left (e i)) ∩ S.Ω.bar from ⟨hwA, hwΩ⟩))
          have hCres : S.Ω.IsRestriction V(C.G) C.Ω :=
            ⟨hCvb, (isRestriction_of_common_full_clockwise hSorder hCorder hCbar).2⟩
          exact hnonrural ⟨e i, C, D, L, M, hsep, hr, hCv, hDv, hI, hstrict, hLr, hCorder,
            hSorder, hCbar, hLM, hb, hCres, hLC⟩)
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
    let g : Fin L.length ↪o Fin n := f.trans (Fin.castOrderIso (List.length_ofFn (f := t))).toOrderEmbedding
    have hg (j : Fin L.length) : t (g j) = L.get j := by
      calc
        t (g j) = (List.ofFn t).get (f j) := by
          rw [List.get_ofFn]
          exact congrArg t (Fin.ext rfl)
        _ = L.get j := (hf j).symm
    refine ⟨g a, g c, g b, P, Q, g.strictMono hac, g.strictMono hcb, ?_, hPz,
      ?_, ?_, ?_, hPQ, hloc⟩
    · simpa only [hg] using hP
    · simpa only [hg] using hQ
    · simpa only [hg] using hcq
    · simpa only [hg] using hQbar
  choose a c b P Q hac hcb hp hpz hq hcz hqb hPQ hloc using vane
  have hcap {i j : Fin m} (hne : i ≠ j) := R.disjoint_interiors (e.injective.ne hne)
  have hPs (i : Fin m) : V(P i) ⊆ V(R.left (e i)) \ V(R.right (e i)) := fun v hv =>
    hloc i ⟨Or.inl hv, fun he => hpz i (he ▸ hv)⟩
  have hQs (i : Fin m) : V(Q i) \ {z} ⊆ V(R.left (e i)) \ V(R.right (e i)) := fun v hv =>
    hloc i ⟨Or.inr hv.1, hv.2⟩
  have hPQs (i j : Fin m) : Disjoint V(P i) V(Q j) := by
    by_cases he : i = j
    · exact he ▸ hPQ i
    · refine Set.disjoint_left.mpr fun v hv hv' =>
        Set.disjoint_left.mp (hcap he) (hPs i hv) (hQs j ⟨hv', fun he' => hpz i (he' ▸ hv)⟩)
  obtain ⟨f, hf⟩ := windmill_of_disjoint_spokes_between_bump_ends ht hd (Nat.lt_succ_self _)
    a b c P Q (hZ hzZ) (fun i => ⟨hac i, hcb i⟩)
    (fun i => ⟨hp i, hpz i⟩) (fun i => ⟨hcz i, hq i, hqb i⟩) hPQs
    (fun i j hne => (hcap hne).mono (hQs i) (hQs j))
    (fun i j hne => (hcap hne).mono (hPs i) (hPs j))
  exact ⟨_, _, _, _, _, hf⟩

/-- A boundary edge cuts off a rural sector when its interval agrees with
the original boundary and contains no interface mark. -/
theorem strict_linked_truncation_of_boundary_edge_in_rural_interval
    {C : Society V E} {B : Graph V E} {a b : V} {e : E}
    (hsep : IsGraphSeparation S.G C.G B) (hr : C.IsRuralSociety)
    (hI : V(C.G) ∩ V(B) ⊆ C.Ω.bar) (haway : Disjoint (V(C.G) ∩ V(B)) (C.Ω.interval a b))
    (hmarks : S.Ω.bar ∩ V(C.G) ⊆ C.Ω.bar)
    (hEdge : C.G.IsLink e a b) (hab : a ≠ b) (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar)
    (hinterval : C.Ω.interval a b = S.Ω.interval a b)
    {L M : List V} (hL : {w | w ∈ L} = S.Ω.interval a b)
    (hCorder : C.Ω.IsClockwiseSeq ([a] ++ (L ++ [b])))
    (houter : S.Ω.IsClockwiseSeq ([a] ++ (L ++ ([b] ++ M))))
    (hbar : {w | w ∈ [a] ++ (L ++ ([b] ++ M))} = S.Ω.bar) (hne : L ≠ []) :
    ∃ W I, IsPlanarTruncation S W I ∧ HasOrderedTruncationLinkage S W ∧ V(W.G).ncard < V(S.G).ncard := by
  classical
  let D := deleteVertices C.G ({a,b} : Set V)
  let J := S.Ω.interval a b
  have hinside : S.Ω.interval a b ⊆ V(C.G) :=
    hinterval ▸ (fun _ hw => C.bar_subset hw.1.1 : C.Ω.interval a b ⊆ V(C.G))
  have hac : a ∈ C.Ω.bar := hmarks ⟨ha, hEdge.left_mem⟩
  have hbc : b ∈ C.Ω.bar := hmarks ⟨hb, hEdge.right_mem⟩
  have hpoint (w : J) : w.val ∈ V(D) := ⟨hinside w.property, w.property.1.2⟩
  let X : Set V := ⋃ w : J, V(reachableComponent D w.val)
  have hXD : X ⊆ V(D) := fun x hx => by
    obtain ⟨w, hw⟩ := mem_iUnion.mp hx
    exact (reachableComponent_le D w.val).vertexSet_mono hw
  have hJX : J ⊆ X := fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩, self_mem_reachableComponent (hpoint ⟨w, hw⟩)⟩
  have hic (w : V) (hw : w ∈ X) (hwc : w ∈ C.Ω.bar) : w ∈ J := by
    by_contra hwo
    have hwD := hXD hw
    obtain ⟨u, hwu⟩ := mem_iUnion.mp hw
    have hcomp := isGraphComponent_reachableComponent (hpoint u)
    obtain ⟨T⟩ := hcomp.2.1.2 _ (self_mem_reachableComponent (hpoint u)) _ hwu
    obtain ⟨P, hP, _, _⟩ := exists_isGraphPathWithEnds_of_walk T
    have hP' := hP.mono (hcomp.1.trans (deleteVertices_le _ _))
    have hnd : Disjoint V(P) ({a,b} : Set V) := Set.disjoint_left.mpr fun x hx hxab =>
      ((hcomp.1.vertexSet_mono (hP.le.vertexSet_mono hx) : x ∈ V(D))).2 hxab
    have huv : u.val ≠ w := fun he => hwo (he ▸ u.property)
    have hwne₁ : w ≠ a := fun he => hwD.2 (Or.inl he)
    have hwne₂ : w ≠ b := fun he => hwD.2 (Or.inr he)
    have hwside := (C.Ω.mem_interval_or_interval_swap hac hbc hwc hab hwne₁ hwne₂).resolve_left
      (fun hw' => hwo (show w ∈ S.Ω.interval a b from hinterval ▸ hw'))
    let Q := singleEdgeSubgraph C.G e
    have hQ := (isGraphPathWithEnds_singleEdgeSubgraph hab hEdge).mono (singleEdgeSubgraph_le _ _)
    have hvQ : V(Q) = ({a,b} : Set V) := vertexSet_singleEdgeSubgraph_eq_pair hEdge
    have hu : u.val ∈ C.Ω.interval a b := hinterval.symm ▸ u.property
    have hcross := C.Ω.crosses_iff_interval.mpr (Or.inl ⟨hu, hwside⟩)
    obtain ⟨_, _, _, hrc⟩ := hr
    exact not_omegaPathsCross_of_isRural hrc ⟨hvQ.symm ▸ hnd.symm, a, b, u.val, w,
      ⟨hQ, hab, hac, hbc⟩, ⟨hP', huv, hu.1.1, hwc⟩, hcross⟩
  let W := X ∪ ({a,b} : Set V)
  have hXc : X ⊆ V(C.G) := hXD.trans (deleteVertices_le _ _).vertexSet_mono
  have hi (w : V) (hw : w ∈ X) (hwb : w ∈ S.Ω.bar) : w ∈ J :=
    hic w hw (hmarks ⟨hwb, hXc hw⟩)
  have hWc : W ⊆ V(C.G) := union_subset hXc (pair_subset hEdge.left_mem hEdge.right_mem)
  let F := C.G.induce W
  let G := (deleteVertices S.G X).deleteEdges E(F)
  have hF : F ≤ S.G := (induce_le hWc).trans hsep.1
  have hG : G ≤ S.G := (deleteEdges_le (G := deleteVertices S.G X)).trans (deleteVertices_le _ _)
  have hXsep {e : E} {u v : V} (hu : u ∈ X) (hl : S.G.IsLink e u v) : e ∈ E(F) := by
    have huND : u ∉ V(B) := fun hv => Set.disjoint_left.mp haway ⟨hXc hu, hv⟩
      (hinterval.symm ▸ hic u hu (hI ⟨hXc hu, hv⟩))
    have heC := (show e ∈ E(C.G) ∪ E(B) from hsep.2.2.2.1.symm ▸ hl.edge_mem).resolve_right
      (fun he => huND ((hsep.2.1.isLink_iff he).mpr hl).left_mem)
    have hlC := (hsep.1.isLink_iff heC).mpr hl
    have hv : v ∈ W := by
      by_cases hvab : v ∈ ({a,b} : Set V)
      · exact Or.inr hvab
      · apply Or.inl
        obtain ⟨w, hw⟩ := mem_iUnion.mp hu
        have hlD : D.IsLink e u v := (deleteVertices_isLink _ _).mpr ⟨hlC,(hXD hu).2,hvab⟩
        exact mem_iUnion.mpr ⟨w, (mem_graphComponent_iff_of_isLink (isGraphComponent_reachableComponent (hpoint w)) hlD).mp hw⟩
    exact ((induce_isLink _ _ _ _ _).mpr ⟨hlC,Or.inl hu,hv⟩).edge_mem
  have hsep' : IsGraphSeparation S.G F G := by
    refine ⟨hF,hG,?_,?_,disjoint_sdiff_right⟩
    · change W ∪ (V(S.G) \ X) = V(S.G)
      apply (union_subset (hWc.trans hsep.1.vertexSet_mono) sdiff_subset).antisymm
      exact fun v hv => by_cases (fun hvx : v ∈ X => Or.inl (Or.inl hvx)) (fun h => Or.inr ⟨hv,h⟩)
    · apply (union_subset hF.edgeSet_mono hG.edgeSet_mono).antisymm
      intro e he
      by_cases heF : e ∈ E(F)
      · exact Or.inl heF
      · obtain ⟨u,v,hl⟩ := S.G.exists_isLink_of_mem_edgeSet he
        exact Or.inr ⟨(deleteVertices_isLink _ _).mpr
          ⟨hl,fun h => heF (hXsep h hl),fun h => heF (hXsep h hl.symm)⟩ |>.edge_mem,heF⟩
  have hK : V(F) ∩ V(G) = ({a,b} : Set V) := by
    change W ∩ (V(S.G) \ X) = _
    have hd : Disjoint ({a,b} : Set V) X := Set.disjoint_left.mpr fun x hx hxX => (hXD hxX).2 hx
    ext w
    constructor
    · rintro ⟨hw | hw,_,hn⟩
      · exact (hn hw).elim
      · exact hw
    · intro hw
      exact ⟨Or.inr hw,hsep.1.vertexSet_mono (pair_subset hEdge.left_mem hEdge.right_mem hw),Set.disjoint_left.mp hd hw⟩
  let U : Society V E := ⟨F, S.Ω.restrict (S.Ω.bar ∩ V(F)) inter_subset_left,
    S.finite_V.subset hF.vertexSet_mono,S.finite_E.subset hF.edgeSet_mono,
    (S.Ω.restrict_bar inter_subset_left).symm ▸ inter_subset_right⟩
  have hUbar : U.Ω.bar = S.Ω.bar ∩ V(F) := S.Ω.restrict_bar inter_subset_left
  have hUΩ : S.Ω.IsRestriction V(F) U.Ω :=
    ⟨hUbar,(S.Ω.isRestriction_restrict (show S.Ω.bar ∩ V(F) ⊆ S.Ω.bar from inter_subset_left)).2⟩
  have hUbar' : {w | w ∈ [a] ++ (L ++ [b])} = U.Ω.bar := by
    rw [hUbar]
    ext w
    change w ∈ _ ↔ w ∈ S.Ω.bar ∩ W
    simp only [List.mem_append,List.mem_singleton,mem_ofPred_eq]
    constructor
    · rintro (rfl | hw | rfl)
      · exact ⟨ha,Or.inr (Or.inl rfl)⟩
      · have hwJ : w ∈ J := (show w ∈ S.Ω.interval a b from hL ▸ (show w ∈ {x | x ∈ L} from hw))
        exact ⟨hwJ.1.1,Or.inl (hJX hwJ)⟩
      · exact ⟨hb,Or.inr (Or.inr rfl)⟩
    · rintro ⟨hw, hx | ha' | hb'⟩
      · exact Or.inr (Or.inl (show w ∈ {x | x ∈ L} from hL.symm ▸ hi w hx hw))
      · exact Or.inl ha'
      · exact Or.inr (Or.inr hb')
  have hUcw : U.Ω.IsClockwiseSeq ([a] ++ (L ++ [b])) :=
    hUΩ.isClockwiseSeq_iff.mpr ⟨fun v hv => hUbar' ▸ hv,
      houter.sublist ((List.Sublist.refl [a]).append ((List.Sublist.refl L).append (List.prefix_append [b] M).sublist))⟩
  have hUmarks : U.Ω.bar = C.Ω.bar ∩ V(F) := by
    refine (subset_inter ?_ U.bar_subset).antisymm ?_
    · intro w hw
      have hv : w ∈ S.Ω.bar ∩ V(F) := hUbar ▸ hw
      exact hmarks ⟨hv.1, hWc hv.2⟩
    · rintro w ⟨hw, hwx | hwa | hwb⟩
      · exact hUbar.symm ▸ ⟨(hic w hwx hw).1.1, Or.inl hwx⟩
      · exact hUbar.symm ▸ ⟨hwa.symm ▸ ha, Or.inr (Or.inl hwa)⟩
      · exact hUbar.symm ▸ ⟨hwb.symm ▸ hb, Or.inr (Or.inr hwb)⟩
  have hUr := ruralSubgraph_of_rural hr (show U.G ≤ C.G from induce_le hWc)
    (show C.Ω.IsRestriction V(U.G) U.Ω from
      ⟨hUmarks, (isRestriction_of_common_full_clockwise hCorder hUcw hUbar').2⟩)
  have hM' : {w | w ∈ [a] ∨ w ∈ [b] ∨ w ∈ M} = S.Ω.bar ∩ V(G) := by
    ext w
    change (w ∈ [a] ∨ w ∈ [b] ∨ w ∈ M) ↔ w ∈ S.Ω.bar ∩ (V(S.G) \ X)
    have nd := houter.1
    simp only [List.singleton_append] at nd
    have out (hm : w ∈ [a] ∨ w ∈ [b] ∨ w ∈ M) : w ∈ S.Ω.bar := by
      apply hbar.subset
      change w ∈ [a] ++ (L ++ ([b] ++ M))
      simp only [List.mem_append]
      exact hm.elim Or.inl (fun h => Or.inr (Or.inr h))
    constructor
    · intro hw
      have hwb := out hw
      refine ⟨hwb,S.bar_subset hwb,fun hx => ?_⟩
      have hL' : w ∈ L := (show w ∈ {x | x ∈ L} from hL.symm ▸ (show w ∈ S.Ω.interval a b from hi w hx hwb))
      simp only [List.mem_singleton] at hw
      rcases hw with rfl | rfl | hm
      · exact (List.nodup_cons.mp nd).1 (List.mem_append_left _ hL')
      · exact (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.2 _ hL' _ List.mem_cons_self rfl
      · exact (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.2 _ hL' _ (List.mem_cons_of_mem _ hm) rfl
    · rintro ⟨hw,_,hx⟩
      have hm : w ∈ {v | v ∈ [a] ++ (L ++ ([b] ++ M))} := hbar.symm ▸ hw
      simp only [List.mem_append,mem_ofPred_eq] at hm
      rcases hm with h | h | h | h
      · exact Or.inl h
      · exact (hx (hJX (show w ∈ S.Ω.interval a b from hL ▸ (show w ∈ {u | u ∈ L} from h)))).elim
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hdM : Disjoint V(F) {w | w ∈ M} := by
    have nd := houter.1
    simp only [List.singleton_append] at nd
    refine Set.disjoint_left.mpr fun w hw hm => ?_
    have hwb := (hM' ▸ (show w ∈ {w | w ∈ [a] ∨ w ∈ [b] ∨ w ∈ M} from Or.inr (Or.inr hm))).1
    rcases hw with hx | rfl | rfl
    · have hwL : w ∈ L := (show w ∈ {x | x ∈ L} from hL.symm ▸ (show w ∈ S.Ω.interval a b from hi w hx hwb))
      exact (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.2 _ hwL _ (List.mem_cons_of_mem _ hm) rfl
    · exact (List.nodup_cons.mp nd).1 (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
    · exact (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.1).1 hm
  let Y := V(G) ∩ (V(F) ∪ S.Ω.bar)

  have hY (w : V) (hw : w ∈ Y) : w ∈ S.Ω.bar := by
    rcases hw.2 with h | h
    · have hm : w ∈ ({a,b} : Set V) := hK ▸ (show w ∈ V(F) ∩ V(G) from ⟨h,hw.1⟩)
      rcases hm with rfl | rfl
      · exact ha
      · exact hb
    · exact h

  let P (w : V) := if hw : w ∈ S.Ω.bar then walkSubgraph (GraphWalk.nil (S.bar_subset hw)) else S.G
  have hPV (w : V) (hw : w ∈ Y) : V(P w) = {w} := by
    simp [P,hY w hw,vertexSet_walkSubgraph,GraphWalk.support]
  have hlinks (w : V) (hw : w ∈ Y) : w ∈ S.Ω.bar ∧ IsGraphPathWithEnds S.G (P w) w w ∧
      V(P w) ∩ V(G) = {w} ∧ V(P w) ∩ S.Ω.bar = {w} := by
    refine ⟨hY w hw,?_,?_,?_⟩
    · simp only [P,dite_eq_left (hY w hw)]
      exact isGraphPathWithEnds_walkSubgraph (List.nodup_singleton w)
    · rw [hPV w hw]
      exact inter_eq_left.mpr (singleton_subset_iff.mpr hw.1)
    · rw [hPV w hw]
      exact inter_eq_left.mpr (singleton_subset_iff.mpr (hY w hw))
  have hproper : (V(F) \ V(G)).Nonempty := by
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil L hne
    have hx := hJX (show w ∈ S.Ω.interval a b from hL ▸ (show w ∈ {x | x ∈ L} from hw))
    exact ⟨w,Or.inl hx,fun h => h.2 hx⟩
  obtain ⟨W', I, ht, hl, _, hlt⟩ := exists_strictly_smaller_ordered_truncation_of_split_rural_cap_with_corners
    (S := S) (A := U) (B := G) hsep' hUr hproper (C₀ := [a]) (C₁ := [b]) (K := [])
    (by simp) (by simp) houter hbar (by simpa using hUcw) (by simpa using hUbar')
    (by change _ = V(F) ∩ V(G); rw [hK]; ext w; simp) hM' hdM (f := id) (P := P) hlinks
    (fun u hu v hv hne => by change Disjoint V(P u) V(P v); rw [hPV u hu, hPV v hv]; exact disjoint_singleton.mpr hne)
    (by simp)
  exact ⟨W',I,ht,hl,hlt⟩

/-- A boundary chord on the side opposite the sole interface mark gives
strict descent when it encloses an old boundary mark. -/
theorem strict_linked_truncation_of_boundary_edge_in_rural_sector
    (_hc : S.IsKConnected 6) {C : Society V E} {B : Graph V E} {z a b : V} {e : E}
    (hsep : IsGraphSeparation S.G C.G B) (hr : C.IsRuralSociety)
    (hI : V(C.G) ∩ V(B) = {z}) (hΩ : S.Ω.IsRestriction V(C.G) C.Ω)
    (hEdge : C.G.IsLink e a b) (hab : a ≠ b) (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar)
    (hz : z ∈ C.Ω.bar) (hzaway : z ∉ S.Ω.interval a b)
    (hinside : S.Ω.interval a b ⊆ V(C.G)) {L M : List V} (hL : {w | w ∈ L} = S.Ω.interval a b)
    (houter : S.Ω.IsClockwiseSeq ([a] ++ (L ++ ([b] ++ M))))
    (hbar : {w | w ∈ [a] ++ (L ++ ([b] ++ M))} = S.Ω.bar) (hne : L ≠ []) :
    ∃ W I, IsPlanarTruncation S W I ∧ HasOrderedTruncationLinkage S W ∧ V(W.G).ncard < V(S.G).ncard := by
  have haC := hΩ.1.symm ▸ (show a ∈ S.Ω.bar ∩ V(C.G) from ⟨ha, hEdge.left_mem⟩)
  have hbC := hΩ.1.symm ▸ (show b ∈ S.Ω.bar ∩ V(C.G) from ⟨hb, hEdge.right_mem⟩)
  have hinterval : C.Ω.interval a b = S.Ω.interval a b := by
    rw [hΩ.interval_eq haC hbC, inter_eq_left]
    exact fun _ hw => hΩ.1.symm ▸ ⟨hw.1.1, hinside hw⟩
  refine strict_linked_truncation_of_boundary_edge_in_rural_interval hsep hr
    (hI.symm ▸ singleton_subset_iff.mpr hz) (hI.symm ▸ disjoint_singleton_left.mpr (hinterval.symm ▸ hzaway))
    hΩ.1.symm.subset hEdge hab ha hb hinterval hL ?_ houter hbar hne
  refine hΩ.isClockwiseSeq_iff.mpr ⟨?_,
    houter.sublist ((List.Sublist.refl [a]).append
      ((List.Sublist.refl L).append (List.prefix_append [b] M).sublist))⟩
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact (List.mem_singleton.mp h).symm ▸ haC
  rcases List.mem_append.mp h with h | h
  · exact hΩ.1.symm ▸ ⟨(show w ∈ S.Ω.interval a b from hL ▸ h).1.1, hinside (hL ▸ h)⟩
  · exact (List.mem_singleton.mp h).symm ▸ hbC

private theorem boundary_interval_eq_marks_in_block {a b : V} {L M : List V}
    (horder : S.Ω.IsClockwiseSeq ([a] ++ (L ++ ([b] ++ M))))
    (hbar : {v | v ∈ [a] ++ (L ++ ([b] ++ M))} = S.Ω.bar) :
    {v | v ∈ L} = S.Ω.interval a b := by
  ext v
  have hh {x y v : V} (hc : S.Ω.IsClockwise3 x v y) : v ∈ S.Ω.interval x y := by
    have h := S.Ω.isClockwise3_iff.mp hc
    exact ⟨⟨h.2.2.2.2.1, fun e => e.elim h.1.symm h.2.2.1⟩,hc⟩
  constructor
  · intro hv
    apply hh
    apply horder.sublist
    exact (List.Sublist.refl [a]).append
      ((List.singleton_sublist.mpr hv).append (List.prefix_append [b] M).sublist)
  · intro hv
    have hvL : v ∈ {v | v ∈ [a] ++ (L ++ ([b] ++ M))} := hbar.symm ▸ hv.1.1
    simp only [mem_ofPred_eq,List.mem_append,List.mem_singleton] at hvL
    rcases hvL with rfl | h | rfl | h
    · exact (hv.1.2 (Or.inl rfl)).elim
    · exact h
    · exact (hv.1.2 (Or.inr rfl)).elim
    · have hv' : S.Ω.IsClockwiseSeq [a, b, v] := horder.sublist (by
        change ([a] ++ ([b] ++ [v])).Sublist _
        simpa only [List.nil_append] using (List.Sublist.refl [a]).append
          ((List.nil_sublist L).append ((List.Sublist.refl [b]).append (List.singleton_sublist.mpr h))))
      have hz : v ∈ S.Ω.interval b a := hh (CyclicPerm.isClockwise3_rotate hv')
      exact (Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hv hz).elim

/-- A consecutive block of strict old roots in a rural cap has no edge
between two of its roots in a vertex-edge minimum linked truncation. -/
theorem no_root_chord_of_rural_cap_of_vertex_edge_minimum
    (hmin : ∀ W I, IsPlanarTruncation S W I → HasOrderedTruncationLinkage S W →
      V(S.G).ncard ≤ V(W.G).ncard ∧ (V(S.G).ncard = V(W.G).ncard → E(S.G).ncard ≤ E(W.G).ncard))
    {C : Society V E} {B : Graph V E}
    (hsep : IsGraphSeparation S.G C.G B) (hr : C.IsRuralSociety)
    (hI : V(C.G) ∩ V(B) ⊆ C.Ω.bar) (hmarks : S.Ω.bar ∩ V(C.G) ⊆ C.Ω.bar)
    {L M N : List V} (houter : S.Ω.IsClockwiseSeq (L ++ M))
    (hbar : {w | w ∈ L ++ M} = S.Ω.bar) (hinner : C.Ω.IsClockwiseSeq (L ++ N))
    (hCbar : {w | w ∈ L ++ N} = C.Ω.bar) (hstrict : Disjoint V(B) {w | w ∈ L})
    {a b : V} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    ¬ C.G.Adj a b := by
  classical
  have ordered {x y : V} (hxy : x ≠ y) {e : E} (hl : C.G.IsLink e x y)
      {P I T : List V} (hL : L = P ++ ([x] ++ (I ++ ([y] ++ T)))) : False := by
    have rotate {Ω : CyclicPerm V} {D : List V} (h : Ω.IsClockwiseSeq (L ++ D)) :
        Ω.IsClockwiseSeq ([x] ++ (I ++ ([y] ++ (T ++ D ++ P)))) := by
      have h' : Ω.IsClockwiseSeq (P ++ ([x] ++ (I ++ ([y] ++ (T ++ D))))) := by
        simpa only [hL, List.append_assoc] using h
      simpa only [List.append_assoc] using h'.append_comm
    have covers {Ω : CyclicPerm V} {D : List V} (h : {v | v ∈ L ++ D} = Ω.bar) :
        {v | v ∈ [x] ++ (I ++ ([y] ++ (T ++ D ++ P)))} = Ω.bar := by
      rw [← h, hL]
      ext v
      simp only [mem_ofPred_eq, List.mem_append]
      tauto
    have hS := rotate houter
    have hC := rotate hinner
    have hSbar := covers hbar
    have hSinterval := boundary_interval_eq_marks_in_block hS hSbar
    have hCinterval := boundary_interval_eq_marks_in_block hC (covers hCbar)
    have hx : x ∈ S.Ω.bar := hSbar ▸ (by simp)
    have hy : y ∈ S.Ω.bar := hSbar ▸ (by simp)
    by_cases he : I = []
    · have hgap : S.Ω.interval x y = ∅ := by rw [← hSinterval, he]; ext w; simp
      obtain ⟨W, U, ht, _, hV, hΩW, hlt⟩ :=
        consecutive_boundary_edge_deletion_is_planarTruncation S (hl.mono hsep.1) hx hy hxy hgap
      have hw : HasOrderedTruncationLinkage S W := by
        obtain ⟨f, Q, hQ, hd, ho⟩ := HasOrderedTruncationLinkage.refl S
        exact ⟨f, Q, by simpa only [hΩW, hV] using hQ, by simpa only [hΩW] using hd,
          by simpa only [hΩW] using ho⟩
      exact (not_lt_of_ge ((hmin W U ht hw).2 (congrArg Set.ncard hV.symm))) hlt
    · have haway : Disjoint (V(C.G) ∩ V(B)) (C.Ω.interval x y) := by
        refine Set.disjoint_left.mpr fun v hv hi => Set.disjoint_left.mp hstrict hv.2 ?_
        rw [hL]
        have hvI : v ∈ {w | w ∈ I} := hCinterval.symm ▸ hi
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hvI))
      have hshort : C.Ω.IsClockwiseSeq ([x] ++ (I ++ [y])) := hC.sublist
        ((List.Sublist.refl [x]).append ((List.Sublist.refl I).append (List.prefix_append [y] _).sublist))
      obtain ⟨W, U, ht, hw, hlt⟩ := strict_linked_truncation_of_boundary_edge_in_rural_interval hsep hr
        hI haway hmarks hl hxy hx hy (hCinterval.symm.trans hSinterval) hSinterval hshort hS hSbar he
      exact (not_lt_of_ge (hmin W U ht hw).1) hlt
  rintro ⟨e, he⟩
  obtain ⟨P, Q, hQ⟩ := List.append_of_mem ha
  have h : b ∈ P ∨ b ∈ Q := by
    have hm : b ∈ P ∨ b = a ∨ b ∈ Q := by simpa only [hQ, List.mem_append, List.mem_cons] using hb
    exact hm.imp_right (fun h => h.resolve_left hab.symm)
  rcases h with h | h
  · obtain ⟨D, F, hF⟩ := List.append_of_mem h
    exact ordered hab.symm he.symm (P := D) (I := F) (T := Q) (by simp [hQ, hF])
  · obtain ⟨D, F, hF⟩ := List.append_of_mem h
    exact ordered hab he (P := P) (I := D) (T := F) (by simp [hQ, hF])

/-- In a minimum linked truncation, a normalized cap with more strict
bumps than interface vertices has no rural augmentation in which its
strict roots retain their consecutive boundary order. -/
theorem NormalizedClosedIntervalCaps.not_rural_augmentation_of_large_bump_packing
    {n k r m : ℕ} {t : Fin n → V} {Z : Set V} {z : V} {U C : Society V E} {D : Graph V E}
    (R : NormalizedClosedIntervalCaps S T Z t k r) (i : Fin r)
    (hc : S.IsKConnected 6)
    (hmin : ∀ W I, IsPlanarTruncation S W I → HasOrderedTruncationLinkage S W →
      V(S.G).ncard ≤ V(W.G).ncard ∧ (V(S.G).ncard = V(W.G).ncard → E(S.G).ncard ≤ E(W.G).ncard))
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hsep : IsGraphSeparation S.G C.G D) (hA : V(C.G) = insert z V(R.left i))
    (hD : V(D) = V(S.G) \ (V(R.left i) \ V(R.right i)))
    (hI : V(C.G) ∩ V(D) = insert z (V(R.left i) ∩ V(R.right i)))
    (hCbar : C.Ω.bar = insert z (V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar)))
    (hCconn : C.IsKConnected 4) (hdel : deleteVertices C.G {z} = R.left i)
    (hlink : HasOrderedTruncationLinkage U C)
    {L M M' : List V}
    (hSorder : S.Ω.IsClockwiseSeq (L ++ M)) (hSbar : {v | v ∈ L ++ M} = S.Ω.bar)
    (hUorder : U.Ω.IsClockwiseSeq (L ++ M')) (hUbar : {v | v ∈ L ++ M'} = U.Ω.bar)
    (hL : {v | v ∈ L} = T.Ω.interval (t (R.lower i)) (t (R.upper i)))
    (hpack : HasStrictBumpPacking T (R.left i) (R.right i) m) (hm : k + 3 < 2 * m) :
    ¬ C.IsRuralSociety := by
  classical
  intro hr
  let A := R.left i
  let B := R.right i
  let I := V(A) ∩ V(B)
  let a₀ := t (R.lower i)
  let b₀ := t (R.upper i)
  have hAC : A ≤ C.G := by simpa only [hdel] using deleteVertices_le C.G ({z} : Set V)
  have hAT := (R.separation i).1
  have hLmem (v : V) : v ∈ L ↔ v ∈ (V(A) ∩ T.Ω.bar) \ V(B) := by
    change v ∈ {v | v ∈ L} ↔ v ∈ (V(A) ∩ T.Ω.bar) \ V(B)
    rw [hL]
    constructor
    · intro hv
      have hl : v ∈ V(A) ∩ T.Ω.bar := (R.left_trace i).symm ▸ Or.inr hv
      refine ⟨hl, fun hb => hv.1.2 ?_⟩
      exact R.boundary_gates i ▸ (show v ∈ I ∩ T.Ω.bar from ⟨⟨hl.1, hb⟩, hl.2⟩)
    · rintro ⟨hv, hn⟩
      rcases (R.left_trace i ▸ hv : v ∈ closedSocietyInterval T.Ω a₀ b₀) with (rfl | rfl) | hi
      · exact (hn ((R.right_trace i).symm ▸ (show a₀ ∈ closedSocietyInterval T.Ω b₀ a₀ from
          Or.inl (Or.inr rfl)) : a₀ ∈ V(B) ∩ T.Ω.bar).1).elim
      · exact (hn ((R.right_trace i).symm ▸ (show b₀ ∈ closedSocietyInterval T.Ω b₀ a₀ from
          Or.inl (Or.inl rfl)) : b₀ ∈ V(B) ∩ T.Ω.bar).1).elim
      · exact hi
  have hLC (v : V) (hv : v ∈ L) : v ∈ C.Ω.bar :=
    hCbar.symm ▸ Or.inr ⟨((hLmem v).mp hv).1.1, Or.inr ((hLmem v).mp hv).1.2⟩
  have hLD : Disjoint V(D) {v | v ∈ L} := by
    refine Set.disjoint_left.mpr fun v hv hvL => ?_
    have hl := (hLmem v).mp hvL
    exact (hD ▸ hv : v ∈ V(S.G) \ (V(A) \ V(B))).2 ⟨hl.1.1, hl.2⟩
  have hmarks : S.Ω.bar ∩ V(C.G) ⊆ C.Ω.bar := by
    rintro v ⟨hv, hvC⟩
    rcases (mem_insert_iff.mp (hA ▸ hvC)) with rfl | hvA
    · exact hCbar.symm ▸ mem_insert _ _
    · have hvT : v ∈ V(deleteVertices S.G Z) := hTG ▸ hAT.vertexSet_mono hvA
      exact hCbar.symm ▸ Or.inr ⟨hvA, Or.inr (hΩ.1.symm ▸ ⟨hv, hvT.2⟩)⟩
  obtain ⟨K, hCo, hK⟩ := hlink.exists_boundary_block_complement hUorder hUbar hLC
  have hKI : {v | v ∈ K} = V(C.G) ∩ V(D) := by
    rw [hK, hCbar, hI]
    ext v
    constructor
    · rintro ⟨rfl | ⟨hvA, hvB | hvT⟩, hn⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hvA, hvB⟩
      · exact Or.inr ⟨hvA, by
          by_contra hvB
          exact hn ((hLmem v).mpr ⟨⟨hvA, hvT⟩, hvB⟩)⟩
    · intro hv
      have hvI : v ∈ V(C.G) ∩ V(D) := hI.symm ▸ hv
      exact ⟨hv.elim (fun e => Or.inl e) (fun h => Or.inr ⟨h.1, Or.inl h.2⟩),
        Set.disjoint_left.mp hLD hvI.2⟩
  have hCb : {v | v ∈ L ++ K} = C.Ω.bar := by
    ext v
    have hJ : v ∈ K ↔ v ∈ C.Ω.bar \ {w | w ∈ L} := by
      change v ∈ {w | w ∈ K} ↔ _
      rw [hK]
    rw [mem_ofPred_eq, List.mem_append, hJ]
    exact ⟨fun h => h.elim (hLC v) And.left,
      fun h => (em (v ∈ L)).elim Or.inl (fun h' => Or.inr ⟨h, h'⟩)⟩
  have hIm : V(C.G) ∩ V(D) ⊆ C.Ω.bar := by
    rw [← hKI, hK]
    exact sdiff_subset
  have hchord (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (hne : x ≠ y) : ¬ C.G.Adj x y :=
    no_root_chord_of_rural_cap_of_vertex_edge_minimum hmin hsep hr hIm hmarks
      hSorder hSbar hCo hCb hLD hx hy hne
  obtain ⟨P, a, b, hd, hP⟩ := hpack
  have hp (j : Fin m) := (hP j).1
  have hPA (j : Fin m) := (hP j).2.1
  have hPB (j : Fin m) := (hP j).2.2
  have hPC (j : Fin m) : IsBump C (P j) (a j) (b j) ∧ Disjoint V(P j) {v | v ∈ K} := by
    have hcP := (hPA j).trans hAC
    have hbar {v : V} (hv : v ∈ V(P j)) (hvT : v ∈ T.Ω.bar) : v ∈ C.Ω.bar :=
      hCbar.symm ▸ Or.inr ⟨(hPA j).vertexSet_mono hv, Or.inr hvT⟩
    have hzP : z ∉ V(P j) := by
      intro hzP
      have hzA : z ∈ V(deleteVertices C.G {z}) := hdel.symm ▸ (hPA j).vertexSet_mono hzP
      exact hzA.2 rfl
    refine ⟨⟨⟨(hp j).1.1.of_le hcP, (hp j).1.2.1,
      hbar (hp j).1.1.left_mem (hp j).1.2.2.1, hbar (hp j).1.1.right_mem (hp j).1.2.2.2⟩, ?_⟩, ?_⟩
    · rintro v ⟨hv, hvC⟩
      rcases mem_insert_iff.mp (hCbar ▸ hvC) with rfl | ⟨_, hvB | hvT⟩
      · exact (hzP hv).elim
      · exact (Set.disjoint_left.mp (hPB j) hv hvB).elim
      · exact (hp j).2 ⟨hv, hvT⟩
    · refine Set.disjoint_left.mpr fun v hv hk => ?_
      have hm : v ∈ insert z I := hI ▸ (hKI ▸ hk : v ∈ V(C.G) ∩ V(D))
      rcases mem_insert_iff.mp hm with rfl | hi
      · exact hzP hv
      · exact Set.disjoint_left.mp (hPB j) hv hi.2
  have hcount := strict_bump_packing_le_of_chordless_rural_boundary_arc hc
    (fun W N hw hl => (hmin W N hw hl).1) hsep hCconn hr hCo hCb hmarks
    (fun v hv => hSorder.2.1 v (List.mem_append_left _ hv)) hKI.symm.subset hchord P a b hPC hd
  have hKn : K.length ≤ k + 1 := by
    have hn := (List.nodup_append.mp hCo.1).2.1
    rw [← List.toFinset_card_of_nodup hn, ← ncard_coe_finset]
    have hset : (↑K.toFinset : Set V) = insert z I := by
      rw [← hI, ← hKI]
      ext v
      simp
    rw [hset]
    exact (ncard_insert_le _ _).trans (Nat.add_le_add_right (R.order_le i) 1)
  omega

/-- Lexicographic minimality excludes every link with distinct ends among the
contiguous roots of a rural cap attached to one boundary hub. -/
theorem no_root_chord_of_rural_boundary_hub_cap_of_vertex_edge_minimum
    (hc : S.IsKConnected 6)
    (hmin : ∀ W I, IsPlanarTruncation S W I → HasOrderedTruncationLinkage S W →
      V(S.G).ncard ≤ V(W.G).ncard ∧ (V(S.G).ncard = V(W.G).ncard → E(S.G).ncard ≤ E(W.G).ncard))
    {C : Society V E} {B : Graph V E} {z : V} (hsep : IsGraphSeparation S.G C.G B) (hr : C.IsRuralSociety)
    (hI : V(C.G) ∩ V(B) = {z}) (hΩ : S.Ω.IsRestriction V(C.G) C.Ω)
    (hz : z ∈ C.Ω.bar) {L M : List V} (houter : S.Ω.IsClockwiseSeq (L ++ M))
    (hbar : {w | w ∈ L ++ M} = S.Ω.bar) (hroot : {w | w ∈ L} ⊆ V(C.G)) (hzL : z ∉ L)
    {a b : V} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) {e : E} : ¬ C.G.IsLink e a b := by
  classical
  have ordered {a b : V} (hab : a ≠ b) (hl : C.G.IsLink e a b)
      {P I T : List V} (hL : L = P ++ ([a] ++ (I ++ ([b] ++ T)))) : False := by
    have hO : S.Ω.IsClockwiseSeq ([a] ++ (I ++ ([b] ++ (T ++ M ++ P)))) := by
      have h : S.Ω.IsClockwiseSeq (P ++ ([a] ++ (I ++ ([b] ++ (T ++ M))))) := by
        simpa only [hL, List.append_assoc] using houter
      simpa only [List.append_assoc] using h.append_comm
    have hB : {w | w ∈ [a] ++ (I ++ ([b] ++ (T ++ M ++ P)))} = S.Ω.bar := by
      rw [← hbar,hL]
      ext v
      simp only [mem_ofPred_eq,List.mem_append]
      tauto
    have hJ := boundary_interval_eq_marks_in_block hO hB
    have hs (w : V) (hw : w ∈ I) : w ∈ L := by
      rw [hL]
      exact List.mem_append_right P (List.mem_append_right [a] (List.mem_append_left _ hw))
    have hi : S.Ω.interval a b ⊆ V(C.G) := fun w hw => hroot (hs w (show w ∈ {v | v ∈ I} from hJ.symm ▸ hw))
    have hzout : z ∉ S.Ω.interval a b := fun h => hzL (hs z (show z ∈ {v | v ∈ I} from hJ.symm ▸ h))
    have ha : a ∈ S.Ω.bar := hB ▸ (show a ∈ {w | w ∈ [a] ++ (I ++ ([b] ++ (T ++ M ++ P)))} from by simp)
    have hb : b ∈ S.Ω.bar := hB ▸ (show b ∈ {w | w ∈ [a] ++ (I ++ ([b] ++ (T ++ M ++ P)))} from by simp)
    by_cases he : I = []
    · have hgap : S.Ω.interval a b = ∅ := by rw [← hJ, he]; ext w; simp
      obtain ⟨W, N, ht, _, hV, hΩW, hlt⟩ :=
        consecutive_boundary_edge_deletion_is_planarTruncation S (hl.mono hsep.1) ha hb hab hgap
      have hw : HasOrderedTruncationLinkage S W := by
        obtain ⟨f,Q,hQ,hd,ho⟩ := HasOrderedTruncationLinkage.refl S
        refine ⟨f,Q,?_,?_,?_⟩
        · simpa only [hΩW,hV] using hQ
        · simpa only [hΩW] using hd
        · simpa only [hΩW] using ho
      exact (not_lt_of_ge ((hmin W N ht hw).2 (congrArg Set.ncard hV.symm))) hlt
    · obtain ⟨W, N, ht, hw, hlt⟩ := strict_linked_truncation_of_boundary_edge_in_rural_sector
        hc hsep hr hI hΩ hl hab ha hb hz hzout hi hJ hO hB he
      exact (not_lt_of_ge (hmin W N ht hw).1) hlt
  intro he
  obtain ⟨P,Q,hQ⟩ := List.append_of_mem ha
  have hm : b ∈ P ∨ b ∈ Q := by
    have h : b ∈ P ∨ b = a ∨ b ∈ Q := by simpa only [hQ,List.mem_append,List.mem_cons] using hb
    exact h.elim Or.inl (fun h => Or.inr (h.resolve_left hab.symm))
  rcases hm with ht | ht
  · obtain ⟨D,F,h⟩ := List.append_of_mem ht
    apply ordered hab.symm he.symm (P := D) (I := F) (T := Q)
    simp [hQ,h]
  · obtain ⟨D,F,h⟩ := List.append_of_mem ht
    apply ordered hab he (P := P) (I := D) (T := F)
    simp [hQ,h]

/-- In a minimum truncation, many empty-interface caps with one boundary
attachment give a windmill or a cap without an edge joining distinct roots. -/
theorem OrderedMinimumBumpRegions.chordless_cap_or_windmill_of_vertex_edge_minimum
    {k r n d : ℕ} (R : OrderedMinimumBumpRegions T k r)
    {Z : Set V} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (hc : S.IsKConnected 6)
    (hmin : ∀ W I, IsPlanarTruncation S W I → HasOrderedTruncationLinkage S W →
      V(S.G).ncard ≤ V(W.G).ncard ∧ (V(S.G).ncard = V(W.G).ncard → E(S.G).ncard ≤ E(W.G).ncard))
    (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hzΩ : z ∈ S.Ω.bar) (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (ha : ∀ i, regionInteriorAttachments S (R.left i) (R.right i) Z ⊆ {z})
    (hi : ∀ i, V(R.left i) ∩ V(R.right i) = ∅) (hr : (34 * d + 1) + Z.ncard + 1 ≤ r) :
    (∃ i : Fin r, ∀ a ∈ R.roots i, ∀ b ∈ R.roots i, a ≠ b → ¬ (R.left i).Adj a b) ∨
    ∃ (a c b : Fin 18 → V) (P Q : Fin 18 → Graph V E), IsWindmill S z a c b P Q := by
  rcases R.rural_augmented_cap_or_windmill_of_empty_interfaces hc hZ hTG hΩ hnc ht hd hzΩ hz ha hi hr with
    h | hw
  · obtain ⟨i, C, D, L, M, hsep, hr, hCv, _, hI, _, hL, _, _, hCbar, hLM, hb, hCres, hLC⟩ := h
    have hzC : z ∈ C.Ω.bar := hCbar ▸ List.mem_cons_self
    have hzL : z ∉ L := by
      intro h
      have hzT := R.roots_boundary i (hL ▸ (show z ∈ {v | v ∈ L} from h))
      exact ((show z ∈ S.Ω.bar ∩ Zᶜ from hΩ.1 ▸ hzT).2) (hz i).1
    have hroot : {v | v ∈ L} ⊆ V(C.G) := fun v hv => hCv.symm ▸ Or.inr (R.roots_left i (hL ▸ hv))
    refine Or.inl ⟨i, fun a haa b hbb hab hadj => ?_⟩
    obtain ⟨e, he⟩ := hadj
    exact no_root_chord_of_rural_boundary_hub_cap_of_vertex_edge_minimum hc hmin hsep hr hI hCres hzC
      hLM hb hroot hzL (show a ∈ {v | v ∈ L} from hL.symm ▸ haa)
      (show b ∈ {v | v ∈ L} from hL.symm ▸ hbb) hab (he.mono hLC)
  · exact Or.inr hw

/-- Many empty-interface caps with one boundary attachment give a windmill
in a vertex-edge minimum ordered-linked planar truncation. -/
theorem OrderedMinimumBumpRegions.windmill_of_boundary_attachment_empty_interfaces
    {k r n d : ℕ} (R : OrderedMinimumBumpRegions T k r)
    {Z : Set V} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (hc : S.IsKConnected 6)
    (hmin : ∀ W I, IsPlanarTruncation S W I → HasOrderedTruncationLinkage S W →
      V(S.G).ncard ≤ V(W.G).ncard ∧ (V(S.G).ncard = V(W.G).ncard → E(S.G).ncard ≤ E(W.G).ncard))
    (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hzΩ : z ∈ S.Ω.bar) (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (ha : ∀ i, regionInteriorAttachments S (R.left i) (R.right i) Z ⊆ {z})
    (hi : ∀ i, V(R.left i) ∩ V(R.right i) = ∅) (hr : (34 * d + 1) + Z.ncard + 1 ≤ r) :
    ∃ (a c b : Fin 18 → V) (P Q : Fin 18 → Graph V E), IsWindmill S z a c b P Q := by
  rcases R.rural_augmented_cap_or_windmill_of_empty_interfaces hc hZ hTG hΩ hnc ht hd hzΩ hz ha hi hr with
    h | hw
  · obtain ⟨i, C, D, L, M, hsep, hr, hCv, _, hI, _, hL, _, _, hCbar, hLM, hb, hCres, hLC⟩ := h
    have hzC : z ∈ C.Ω.bar := hCbar ▸ List.mem_cons_self
    have hzL : z ∉ L := by
      intro h
      have hzT := R.roots_boundary i (hL ▸ (show z ∈ {v | v ∈ L} from h))
      exact ((show z ∈ S.Ω.bar ∩ Zᶜ from hΩ.1 ▸ hzT).2) (hz i).1
    have hroot : {v | v ∈ L} ⊆ V(C.G) := fun v hv => hCv.symm ▸ Or.inr (R.roots_left i (hL ▸ hv))
    have hchord (x : V) (hx : x ∈ C.Ω.bar) (y : V) (hy : y ∈ C.Ω.bar)
        (hxz : x ≠ z) (hyz : y ≠ z) (hn : x ≠ y) : ¬ C.G.Adj x y := by
      rintro ⟨e, he⟩
      have hxL : x ∈ L := (List.mem_cons.mp (show x ∈ {v | v ∈ z :: L} from
        hCbar.symm ▸ hx)).resolve_left hxz
      have hyL : y ∈ L := (List.mem_cons.mp (show y ∈ {v | v ∈ z :: L} from
        hCbar.symm ▸ hy)).resolve_left hyz
      exact no_root_chord_of_rural_boundary_hub_cap_of_vertex_edge_minimum hc hmin hsep hr hI hCres hzC
        hLM hb hroot hzL hxL hyL hn he
    obtain ⟨P, a, b, hP, hPA, _⟩ := R.interior_bump i
    have hzP : z ∉ V(P) := by
      intro hzP
      have hzT : z ∈ V(T.G) := hP.1.1.le.vertexSet_mono hzP
      rw [hTG] at hzT
      exact hzT.2 (hz i).1
    have hPc : IsBump C P a b := by
      have hm (v : V) (hv : v ∈ V(P)) (hvt : v ∈ T.Ω.bar) : v ∈ C.Ω.bar :=
        hCres.1 ▸ ⟨hΩ.bar_subset hvt, hLC.vertexSet_mono (hPA.vertexSet_mono hv)⟩
      refine ⟨⟨⟨hPA.trans hLC, hP.1.1.2⟩, hP.1.2.1,
        hm a hP.1.1.left_mem hP.1.2.2.1, hm b hP.1.1.right_mem hP.1.2.2.2⟩, ?_⟩
      rintro v ⟨hvP,hvC⟩
      have hvS := (show v ∈ S.Ω.bar ∩ V(C.G) from hCres.1 ▸ hvC).1
      have hvTG : v ∈ V(T.G) := hP.1.1.le.vertexSet_mono hvP
      rw [hTG] at hvTG
      exact hP.2 ⟨hvP, hΩ.1.symm ▸ ⟨hvS, hvTG.2⟩⟩
    obtain ⟨W, I, ht, hl, hlt⟩ := strict_truncation_of_chordless_rural_boundary_hub_cap
      hc hsep hr hI hCres hzC hchord hPc hzP
    exact (not_lt_of_ge (hmin W I ht hl).1 hlt).elim
  · exact hw

/-- A minimum left side meets another left side only in their interfaces. -/
theorem OrderedMinimumBumpRegions.left_vertices_in_other_right {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) {i j : Fin r} (hij : i ≠ j) :
    V(R.left i) ⊆ V(R.right j) := by
  let A := R.left i
  let B := R.right i
  let C := R.left j
  let D := R.right j
  let L := subgraphInter T.G A D
  let H := subgraphUnion T.G B C
  let L' := subgraphInter T.G B C
  let H' := subgraphUnion T.G A D
  have h₁ : IsGraphSeparation T.G L H :=
    Society.isGraphSeparation_inter_union (R.separation i) (IsGraphSeparation.symm (R.separation j))
  have h₂ : IsGraphSeparation T.G L' H' :=
    IsGraphSeparation.symm
      (Society.isGraphSeparation_union_inter (R.separation i) (IsGraphSeparation.symm (R.separation j)))
  have hroots {a b : Fin r} (hab : a ≠ b) : R.roots a ⊆ T.Ω.bar \ R.roots b :=
    fun v hv => ⟨R.roots_boundary a hv, fun h => Set.disjoint_left.mp (R.disjoint_roots hab) hv h⟩
  have hL : R.roots i ⊆ V(L) :=
    subset_inter (R.roots_left i) ((hroots hij).trans (R.complement_right j))
  have hH : T.Ω.bar \ R.roots i ⊆ V(H) := (R.complement_right i).trans subset_union_left
  have hL' : R.roots j ⊆ V(L') :=
    subset_inter ((hroots hij.symm).trans (R.complement_right i)) (R.roots_left j)
  have hH' : T.Ω.bar \ R.roots j ⊆ V(H') := (R.complement_right j).trans subset_union_right
  have hle := R.minimum i L H h₁ hL hH
  have hle' := R.minimum j L' H' h₂ hL' hH'
  have hsum := Society.ncard_separator_inter_union_add_le T.finite_V
    (R.separation i) (IsGraphSeparation.symm (R.separation j))
  change (V(L) ∩ V(H)).ncard + (V(H') ∩ V(L')).ncard ≤ (V(A) ∩ V(B)).ncard +
    (V(D) ∩ V(C)).ncard at hsum
  rw [inter_comm V(H'), inter_comm V(D)] at hsum
  change (V(A) ∩ V(B)).ncard ≤ (V(L) ∩ V(H)).ncard at hle
  change (V(C) ∩ V(D)).ncard ≤ (V(L') ∩ V(H')).ncard at hle'
  have hcard : (V(L) ∩ V(H)).ncard = (V(A) ∩ V(B)).ncard := by omega
  have he := R.minimal_left i L H h₁ hL hH hcard
    (subgraphInter_le_left (R.separation i).1 (R.separation j).2.1)
  intro v hv
  have hvL : v ∈ V(L) := he.symm ▸ hv
  exact hvL.2

private theorem path_to_region_interface {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) {w a : V} {P : Graph V E}
    (hP : IsFromToPathWithEnds (R.left i) P (R.roots i)
      (V(R.left i) ∩ V(R.right i)) a w) :
    IsGraphPathWithEnds T.G P a w ∧ a ∈ R.roots i ∧
      V(P) \ {w} ⊆ V(R.left i) \ V(R.right i) ∧ V(P) ∩ T.Ω.bar ⊆ {a, w} := by
  refine ⟨hP.1.mono (R.separation i).1, hP.left_mem_X, ?_, ?_⟩
  · rintro v ⟨hv, hne⟩
    refine ⟨hP.1.le.vertexSet_mono hv, fun hvR => hne ?_⟩
    exact hP.eq_right_of_mem_Y hv ⟨hP.1.le.vertexSet_mono hv, hvR⟩
  · rintro v ⟨hv, hvbar⟩
    by_cases hvr : v ∈ R.roots i
    · exact Or.inl (hP.eq_left_of_mem_X hv hvr)
    · exact Or.inr (hP.eq_right_of_mem_Y hv
        ⟨hP.1.le.vertexSet_mono hv, R.complement_right i ⟨hvbar, hvr⟩⟩)

private theorem bump_in_original_society {Z : Set V} (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) {P : Graph V E} {a b : V} (hP : IsBump T P a b) :
    IsBump S P a b := by
  refine ⟨⟨hP.1.1.mono (hTG ▸ deleteVertices_le _ _), hP.1.2.1,
    hΩ.bar_subset hP.1.2.2.1, hΩ.bar_subset hP.1.2.2.2⟩, ?_⟩
  rintro v ⟨hv, hvbar⟩
  exact hP.2 ⟨hv, hΩ.1.symm ▸ ⟨hvbar,
    (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hP.1.1.le.vertexSet_mono hv).2⟩⟩

/-- An exterior path from an interface can stop at the first other cap
it meets. The exterior choice is independent of the path into the source cap. -/
theorem OrderedMinimumBumpRegions.exit_from_interface_with_first_contact {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (J : Set (Fin r))
    (hJ : J.Pairwise fun i j => Disjoint V(R.left i) V(R.left j))
    (hlink : ∀ j ∈ J, ∀ w ∈ V(R.left j) ∩ V(R.right j), ∃ c ∈ R.roots j, ∃ F ≤ R.left j,
      IsGraphPathWithEnds T.G F w c ∧ V(F) ∩ T.Ω.bar ⊆ {w, c})
    {i : Fin r} (hi : i ∈ J) {w : V} (hwK : w ∈ V(R.left i) ∩ V(R.right i))
    (hw : w ∉ T.Ω.bar) :
    ∃ b ∈ T.Ω.bar \ R.roots i, ∃ Q, IsGraphPathWithEnds T.G Q w b ∧
      V(Q) ∩ V(R.left i) = {w} ∧ V(Q) ∩ T.Ω.bar ⊆ {b} ∧
      ∃ K : Finset (Fin r), K.card ≤ 1 ∧
        ∀ j ∈ J, j ≠ i → j ∉ K → Disjoint V(Q) V(R.left j) := by
  classical
  let Y := T.Ω.bar \ R.roots i
  let U : Society V E := ⟨T.G, T.Ω.restrict Y sdiff_subset, T.finite_V, T.finite_E,
    (T.Ω.restrict_bar sdiff_subset).symm ▸ sdiff_subset.trans T.bar_subset⟩
  have hU : U.Ω.bar = Y := T.Ω.restrict_bar sdiff_subset
  let D := Y ∪ ⋃ j : {j // j ∈ J ∧ j ≠ i}, V(R.left j.val)
  obtain ⟨f, L, hL, _⟩ := exterior_linkage_of_minimum_separation (U := U) (R.separation i)
    (R.roots_left i) (R.complement_right i) hU.symm.subset (R.minimum i)
  have hLw := hL w ⟨hwK.1, Or.inl hwK.2⟩
  obtain ⟨b, hb, M, hML, hM, hMD, _⟩ := hLw.2.1.exists_first_hit
    (show (V(L w) ∩ D).Nonempty from ⟨f w, hLw.2.1.right_mem, Or.inl (hU ▸ hLw.1)⟩)
  have hMT := hM.mono hLw.2.1.le
  have hMA : V(M) ∩ V(R.left i) = {w} :=
    (show V(M) ∩ V(R.left i) ⊆ {w} from
      fun _ h => hLw.2.2 ▸ ⟨hML.vertexSet_mono h.1, h.2⟩).antisymm
      (singleton_subset_iff.mpr ⟨hMT.left_mem, hwK.1⟩)
  have first {v : V} (hv : v ∈ V(M)) (hvD : v ∈ D) : v = b :=
    mem_singleton_iff.mp (hMD ▸ ⟨hv, hvD⟩)
  have hMb : V(M) ∩ T.Ω.bar ⊆ {b} := by
    rintro v ⟨hvM, hv⟩
    by_cases hh : v ∈ R.roots i
    · have he : v = w := mem_singleton_iff.mp
        (hMA ▸ (show v ∈ V(M) ∩ V(R.left i) from ⟨hvM, R.roots_left i hh⟩))
      exact (hw (he ▸ hv)).elim
    · exact first hvM (Or.inl ⟨hv, hh⟩)
  have cap {j : Fin r} (hj : j ∈ J) (hne : j ≠ i) :
      V(M) ∩ V(R.left j) ⊆ {b} := by
    rintro v ⟨hvM, hv⟩
    exact first hvM (Or.inr (mem_iUnion.mpr ⟨⟨j, hj, hne⟩, hv⟩))
  by_cases hbY : b ∈ Y
  · refine ⟨b, hbY, M, hMT, hMA, hMb, ?_⟩
    by_cases h : ∃ j : {j // j ∈ J ∧ j ≠ i}, b ∈ V(R.left j.val)
    · obtain ⟨j, hj⟩ := h
      refine ⟨{j.val}, by simp, fun l hl hli hlj => Set.disjoint_left.mpr fun v hv hvL => ?_⟩
      have he := mem_singleton_iff.mp (cap hl hli ⟨hv, hvL⟩)
      have hne : l ≠ j.val := by simpa using hlj
      exact Set.disjoint_left.mp (hJ j.2.1 hl hne.symm) hj (he ▸ hvL)
    · refine ⟨∅, by simp, fun j hj hji _ => Set.disjoint_left.mpr fun v hv hvJ => ?_⟩
      have he := mem_singleton_iff.mp (cap hj hji ⟨hv, hvJ⟩)
      exact h ⟨⟨j, hj, hji⟩, he ▸ hvJ⟩
  obtain ⟨j, hjb⟩ := mem_iUnion.mp (hb.2.resolve_left hbY)
  have hbK : b ∈ V(R.left j.val) ∩ V(R.right j.val) := by
    obtain ⟨v, hv, hvK⟩ := exists_mem_inter_of_isGraphPathWithEnds (R.separation j.val)
      hMT.symm hjb (R.left_vertices_in_other_right j.2.2.symm hwK.1)
    exact (first hv (Or.inr (mem_iUnion.mpr ⟨j, hvK.1⟩))) ▸ hvK
  obtain ⟨d, hd, F, hF, hFpath, hFbar⟩ := hlink j.val j.2.1 b hbK
  have hmeet : V(M) ∩ V(F) = {b} :=
    subset_antisymm (fun v hv => cap j.2.1 j.2.2 ⟨hv.1, hF.vertexSet_mono hv.2⟩)
      (singleton_subset_iff.mpr ⟨hMT.right_mem, hFpath.left_mem⟩)
  have hdout : d ∉ R.roots i := fun h => Set.disjoint_left.mp (R.disjoint_roots j.2.2) hd h
  have hnb : b ∉ T.Ω.bar := fun h =>
    hbY ⟨h, fun hbroot => Set.disjoint_left.mp (hJ hi j.2.1 j.2.2.symm) (R.roots_left i hbroot) hjb⟩
  let Q := subgraphUnion T.G M F
  have hQv : V(Q) = V(M) ∪ V(F) := vertexSet_subgraphUnion _ _ _
  have hFd : Disjoint V(F) V(R.left i) := (hJ j.2.1 hi j.2.2).mono_left hF.vertexSet_mono
  refine ⟨d, ⟨R.roots_boundary j.val hd, hdout⟩, Q, hMT.subgraphUnion hFpath hmeet, ?_, ?_, {j.val}, by simp, ?_⟩
  · rw [hQv, union_inter_distrib_right, hMA, hFd.inter_eq, union_empty]
  · rw [hQv]
    rintro v ⟨hvM | hvF, hv⟩
    · exact (hnb ((mem_singleton_iff.mp (hMb ⟨hvM, hv⟩)) ▸ hv)).elim
    · exact (hFbar ⟨hvF, hv⟩).elim (fun h => (hnb (h ▸ hv)).elim) id
  · intro l hl hli hlj
    have hne : l ≠ j.val := by simpa using hlj
    rw [hQv, disjoint_union_left]
    refine ⟨Set.disjoint_left.mpr fun v hvM hvL => ?_,
      (hJ j.2.1 hl hne.symm).mono_left hF.vertexSet_mono⟩
    have he := mem_singleton_iff.mp (cap hl hli ⟨hvM, hvL⟩)
    exact Set.disjoint_left.mp (hJ j.2.1 hl hne.symm) hjb (he ▸ hvL)

private theorem OrderedMinimumBumpRegions.add_cap_path_to_exit {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) {i : Fin r} {a w b : V} {P M : Graph V E}
    (hP : IsGraphPathWithEnds (R.left i) P a w) (ha : a ∈ R.roots i)
    (hPbar : V(P) ∩ T.Ω.bar ⊆ {a, w})
    (hw : w ∉ T.Ω.bar) (hb : b ∈ T.Ω.bar \ R.roots i)
    (hM : IsGraphPathWithEnds T.G M w b) (hMA : V(M) ∩ V(R.left i) = {w})
    (hMb : V(M) ∩ T.Ω.bar ⊆ {b}) :
    IsBump T (subgraphUnion T.G P M) a b ∧
      V(subgraphUnion T.G P M) ∩ V(R.left i) = V(P) := by
  have hPT := hP.mono (R.separation i).1
  have meet : V(P) ∩ V(M) = {w} :=
    (show V(P) ∩ V(M) ⊆ {w} from fun _ hv => hMA ▸ ⟨hv.2, hP.le.vertexSet_mono hv.1⟩).antisymm
      (singleton_subset_iff.mpr ⟨hPT.right_mem, hM.left_mem⟩)
  refine ⟨⟨⟨hPT.subgraphUnion hM meet, fun he => hb.2 (he ▸ ha), R.roots_boundary i ha, hb.1⟩, ?_⟩, ?_⟩
  · rw [vertexSet_subgraphUnion]
    rintro v ⟨hvP | hvM, hv⟩
    · exact (hPbar ⟨hvP, hv⟩).elim Or.inl (fun he => (hw (he ▸ hv)).elim)
    · exact Or.inr (hMb ⟨hvM, hv⟩)
  · rw [vertexSet_subgraphUnion, union_inter_distrib_right,
      inter_eq_left.mpr hP.le.vertexSet_mono, hMA]
    exact union_eq_left.mpr (singleton_subset_iff.mpr hPT.right_mem)

/-- An exit through a specified longitude can stop on the first other
cap it meets and finish inside that cap. -/
theorem OrderedMinimumBumpRegions.exiting_bump_with_first_contact {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (J : Set (Fin r))
    (hJ : J.Pairwise fun i j => Disjoint V(R.left i) V(R.left j))
    (hlink : ∀ j ∈ J, ∀ w ∈ V(R.left j) ∩ V(R.right j), ∃ c ∈ R.roots j, ∃ F ≤ R.left j,
      IsGraphPathWithEnds T.G F w c ∧ V(F) ∩ T.Ω.bar ⊆ {w, c})
    {i : Fin r} (hi : i ∈ J) {a w : V} {P : Graph V E}
    (hP : IsFromToPathWithEnds (R.left i) P (R.roots i) (V(R.left i) ∩ V(R.right i)) a w)
    (hw : w ∉ T.Ω.bar) :
    ∃ b ∉ R.roots i, ∃ Q, IsBump T Q a b ∧ V(Q) ∩ V(R.left i) = V(P) ∧
      ∃ K : Finset (Fin r), K.card ≤ 1 ∧
        ∀ j ∈ J, j ≠ i → j ∉ K → Disjoint V(Q) V(R.left j) := by
  obtain ⟨b, hb, M, hM, hMA, hMb, K, hK, havo⟩ :=
    R.exit_from_interface_with_first_contact J hJ hlink hi hP.right_mem_Y hw
  obtain ⟨_, ha, _, hPbar⟩ := path_to_region_interface R i hP
  obtain ⟨hB, hV⟩ := R.add_cap_path_to_exit hP.1 ha hPbar hw hb hM hMA hMb
  refine ⟨b, hb.2, subgraphUnion T.G P M, hB, hV, K, hK, fun j hj hji hjK => ?_⟩
  rw [vertexSet_subgraphUnion, disjoint_union_left]
  exact ⟨(hJ hi hj hji.symm).mono_left hP.1.le.vertexSet_mono, havo j hj hji hjK⟩

private theorem exists_subfamily_avoiding_contacts {ι : Type} [DecidableEq ι]
    (f : ι → ι) (s : Finset ι) :
    ∃ I ⊆ s, s.card ≤ 3 * I.card ∧ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → f i ≠ j := by
  classical
  induction s using Finset.strongInductionOn
  next s ih =>
    by_cases hs : s.Nonempty
    swap
    · have he := Finset.not_nonempty_iff_eq_empty.mp hs
      exact ⟨∅, Finset.empty_subset _, by simp [he], by simp⟩
    obtain ⟨v, hv, hvcard⟩ := Finset.exists_card_fiber_le_of_card_le_mul (f := f) hs
      (by simp : s.card ≤ s.card * 1)
    let K := (s.filter fun i => f i = v) ∪ {v, f v}
    have hK : K.card ≤ 3 := by
      have hpair := Finset.card_insert_le v ({f v} : Finset ι)
      rw [Finset.card_singleton] at hpair
      exact (Finset.card_union_le _ _).trans (by omega)
    have hvK : v ∈ K := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have hss : s \ K ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h =>
      (Finset.mem_sdiff.mp (h.symm ▸ hv)).2 hvK⟩
    obtain ⟨I, hI, hcard, havo⟩ := ih (s \ K) hss
    have hvI : v ∉ I := fun h => (Finset.mem_sdiff.mp (hI h)).2 hvK
    refine ⟨insert v I, Finset.insert_subset hv (hI.trans Finset.sdiff_subset), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hvI, Nat.mul_succ]
      have hcover : s ⊆ (s \ K) ∪ K := fun i hi =>
        by_cases (fun h : i ∈ K => Finset.mem_union_right _ h)
          (fun h => Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩))
      exact (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (by omega))
    · intro i hi j hj hne
      rcases Finset.mem_insert.mp hi with hiv | hiI
      · subst i
        intro he
        have hjI := (Finset.mem_insert.mp hj).resolve_left (Ne.symm hne)
        exact (Finset.mem_sdiff.mp (hI hjI)).2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem
          (he ▸ Finset.mem_singleton_self _)))
      · rcases Finset.mem_insert.mp hj with hjv | hjI
        · subst j
          intro he
          obtain ⟨hiS, hiK⟩ := Finset.mem_sdiff.mp (hI hiI)
          exact hiK (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiS, he⟩))
        · exact havo i hiI j hjI hne

/-- When caps have separated bag supports, a packing of already bracketed
exits can retain every other exit. The intervening source then separates
the retained bumps from the other retained spokes, with their ends intact. -/
theorem windmill_or_small_transversal_of_bracketed_exits_in_separated_caps
    {n r d m : ℕ} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (A : Fin r → Set V) (hA : ∀ i, A i ⊆ V(S.G))
    (ha : ∀ i j, i < j → ∀ p q : Fin n, (A i ∩ V(X p)).Nonempty → (A j ∩ V(X q)).Nonempty → p < q)
    (a b c root : Fin r → Fin n) (P Q : Fin r → Graph V E) (hz : z ∈ V(S.G))
    (horder : ∀ i, a i < c i ∧ c i < b i)
    (hP : ∀ i, IsBump S (P i) (t (a i)) (t (b i)) ∧ z ∉ V(P i))
    (hr : ∀ i, t (root i) ∈ V(P i) ∩ A i)
    (hQ : ∀ i, t (c i) ≠ z ∧ IsGraphPathWithEnds S.G (Q i) z (t (c i)) ∧
      V(Q i) ∩ S.Ω.bar ⊆ {z, t (c i)})
    (hQA : ∀ i, V(Q i) \ {z} ⊆ A i) (hPQ : ∀ i, Disjoint V(P i) V(Q i)) :
    (∃ e : Fin m → Fin r, IsWindmill S z (t ∘ a ∘ e) (t ∘ c ∘ e) (t ∘ b ∘ e) (P ∘ e) (Q ∘ e)) ∨
    ∃ Y ⊆ V(S.G), Y.ncard ≤ (2 * m - 1) * (2 * d) ∧ ∀ i, (V(P i) ∩ Y).Nonempty := by
  rcases ordered_exits_or_small_transversal (m := 2 * m) ht hd a b P (fun i => (hP i).1) with
    ⟨g, hg, ho, hPg⟩ | hy
  · have hrootA (i : Fin r) : (A i ∩ V(X (root i))).Nonempty :=
      ⟨_, (hr i).2, ht.mem_vertexSet _⟩
    have hrootP (i : Fin r) : (V(P i) ∩ V(X (root i))).Nonempty :=
      ⟨_, (hr i).1, ht.mem_vertexSet _⟩
    have hmono : StrictMono g := by
      intro i j hij
      apply lt_of_not_ge
      intro h
      have h' : g j < g i := lt_of_le_of_ne h (hg.ne hij.ne.symm)
      exact (not_lt_of_ge (ha _ _ h' _ _ (hrootA (g j)) (hrootA (g i))).le)
        (ho _ _ hij _ _ (hrootP (g i)) (hrootP (g j)))
    let f (i : Fin m) : Fin (2 * m) := ⟨2 * i.val, by have := i.isLt; omega⟩
    let e := g ∘ f
    have hf : StrictMono f := fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)
    have mid {i j : Fin m} (h : i < j) : ∃ k, f i < k ∧ k < f j := by
      have hh : i.val < j.val := h
      exact ⟨⟨2 * i.val + 1, by have := j.isLt; omega⟩,
        (show 2 * i.val < 2 * i.val + 1 by omega), (show 2 * i.val + 1 < 2 * j.val by omega)⟩
    have hno {i j : Fin m} (hij : i ≠ j) : Disjoint V(P (e i)) (A (e j)) := by
      refine Set.disjoint_left.mpr fun v hvP hvA => ?_
      obtain ⟨p, hp⟩ := some_bag_contains ht (hA _ hvA)
      rcases lt_or_gt_of_ne hij with h | h
      · obtain ⟨k, hik, hkj⟩ := mid h
        exact (not_lt_of_ge (ha _ _ (hmono hkj) _ _ (hrootA (g k)) ⟨v, hvA, hp⟩).le)
          (ho _ _ hik _ _ ⟨v, hvP, hp⟩ (hrootP (g k)))
      · obtain ⟨k, hjk, hki⟩ := mid h
        exact (not_lt_of_ge (ha _ _ (hmono hjk) _ _ ⟨v, hvA, hp⟩ (hrootA (g k))).le)
          (ho _ _ hki _ _ (hrootP (g k)) ⟨v, hvP, hp⟩)
    refine Or.inl ⟨e, windmill_of_separated_spokes_between_bump_ends ht
      (a ∘ e) (b ∘ e) (c ∘ e) (P ∘ e) (Q ∘ e) hz (fun i => horder (e i))
      (fun i => hP (e i)) (fun i => hQ (e i)) ?_ ?_ ?_ ?_⟩
    · exact fun i j hij => ho _ _ (hf hij) _ _
        ⟨_, (hP (e i)).1.1.1.right_mem, ht.mem_vertexSet _⟩
        ⟨_, (hP (e j)).1.1.1.left_mem, ht.mem_vertexSet _⟩
    · exact fun _ _ h => hPg (hf.injective.ne h)
    · intro i j
      by_cases he : i = j
      · exact he ▸ hPQ (e i)
      · exact Set.disjoint_left.mpr fun v hp hq =>
          Set.disjoint_left.mp (hno he) hp (hQA _ ⟨hq, fun he => (hP (e i)).2 (he ▸ hp)⟩)
    · intro i j hij
      refine Set.disjoint_left.mpr fun v hv hw => ?_
      have hvi := hQA _ hv
      have hvj := hQA _ hw
      obtain ⟨p, hp⟩ := some_bag_contains ht (hA _ hvi)
      rcases lt_or_gt_of_ne hij with h | h
      · exact (lt_irrefl p) (ha _ _ (hmono (hf h)) p p ⟨v, hvi, hp⟩ ⟨v, hvj, hp⟩)
      · exact (lt_irrefl p) (ha _ _ (hmono (hf h)) p p ⟨v, hvj, hp⟩ ⟨v, hvi, hp⟩)
  · exact Or.inr hy

/-- A longitude whose interior arm can be avoided by a spoke to a root
on either side of its end in the linear enumeration. -/
def OrderedMinimumBumpRegions.HasTwoSidedLongitude {k r n : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) (S : Society V E)
    (t : Fin n → V) (z : V) : Prop :=
  ∃ (a : Fin n) (w : V) (L : Graph V E) (c : Bool → Fin n) (Q : Bool → Graph V E),
    IsFromToPathWithEnds (R.left i) L (R.roots i) (V(R.left i) ∩ V(R.right i)) (t a) w ∧
    w ∉ T.Ω.bar ∧ c false < a ∧ a < c true ∧
    ∀ ε, t (c ε) ∈ R.roots i ∧ t (c ε) ≠ z ∧ IsGraphPathWithEnds S.G (Q ε) z (t (c ε)) ∧
      V(Q ε) ∩ S.Ω.bar ⊆ {z, t (c ε)} ∧ V(Q ε) \ {z} ⊆ V(R.left i) ∧ Disjoint V(L) V(Q ε)

/-- A perimeter with its longitudes in boundary order supplies a
two-sided longitude when every gap misses a perimeter neighbour. -/
theorem OrderedMinimumBumpRegions.hasTwoSidedLongitude_of_perimeter {k r n : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) {Z : Set V}
    (hTG : T.G = deleteVertices S.G Z) {z : V} (hz : z ∈ Z) {t : Fin n → V}
    {x y : V} {W : GraphWalk (R.left i) x y} (hW : W.IsSimple)
    {m : ℕ} (hm : 0 < m) (p : Fin (m + 1) ↪o Fin W.support.length)
    (hp₀ : (p 0).val = 0) (hp₁ : (p (Fin.last m)).val + 1 = W.support.length)
    (a : Fin (m + 1) → Fin n) (ha : StrictMono a) (L : Fin (m + 1) → Graph V E)
    (hL : ∀ j, IsFromToPathWithEnds (R.left i) (L j) (R.roots i) (V(R.left i) ∩ V(R.right i))
      (t (a j)) (W.support.get (p j)))
    (houter : ∀ j, t (a j) ∈ S.Ω.bar)
    (hLbar : ∀ j, V(L j) ∩ S.Ω.bar ⊆ {t (a j)})
    (hLP : ∀ j, V(L j) ∩ V(walkSubgraph W) = {W.support.get (p j)})
    (hLd : Pairwise fun j l => Disjoint V(L j) V(L l))
    (hbar : ∀ v ∈ V(walkSubgraph W) ∩ S.Ω.bar, ∃ j, W.support.get (p j) = v ∧ t (a j) = v)
    (hinner : ∀ j : Fin (m + 1), 0 < j → j < Fin.last m → W.support.get (p j) ∉ T.Ω.bar)
    (hgap : ∀ j : Fin m, ∃ l : Fin W.support.length,
      S.G.Adj z (W.support.get l) ∧ l ∉ Icc (p j.castSucc) (p j.succ)) :
    R.HasTwoSidedLongitude i S t z := by
  classical
  have hA : R.left i ≤ S.G := (R.separation i).1.trans (hTG ▸ deleteVertices_le S.G Z)
  have hzA : z ∉ V(R.left i) := fun h =>
    (show z ∈ V(deleteVertices S.G Z) from hTG ▸ (R.separation i).1.vertexSet_mono h).2 hz
  obtain ⟨j, hspoke⟩ := two_sided_spokes_of_perimeter_neighbours hA hzA hW hm p hp₀ hp₁
    (t ∘ a) L (fun l => ⟨(hL l).1.symm, houter l, hLP l, hLbar l⟩) hLd hbar hgap
  choose l hl Q hzQ hQ hbQ hQi hdQ using hspoke
  have hj₀ : 0 < j := (Fin.zero_le (l false)).trans_lt (hl false)
  have hj₁ : j < Fin.last m := (show j < l true from hl true).trans_le (Fin.le_last _)
  exact ⟨a j, _, L j, a ∘ l, Q, hL j, hinner j hj₀ hj₁, ha (hl false), ha (hl true),
    fun ε => ⟨(hL (l ε)).left_mem_X, hzQ ε, hQ ε, hbQ ε, hQi ε, (hdQ ε).symm⟩⟩

/-- Two choices of inward longitude to the same gate can bracket an
exit on either side. The inward paths avoid both possible spokes. -/
def OrderedMinimumBumpRegions.HasOrderedLongitudeChoices {k r n : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) (S : Society V E)
    (t : Fin n → V) (z : V) : Prop :=
  ∃ w ∈ V(R.left i) ∩ V(R.right i), w ∉ T.Ω.bar ∧ ∃ (a c : Bool → Fin n) (L Q : Bool → Graph V E),
    (∀ ε, IsGraphPathWithEnds (R.left i) (L ε) (t (a ε)) w ∧ t (a ε) ∈ R.roots i ∧
      V(L ε) ∩ T.Ω.bar ⊆ {t (a ε), w} ∧ (if ε then a ε < c ε else c ε < a ε) ∧
      t (c ε) ∈ R.roots i ∧ t (c ε) ≠ z ∧ IsGraphPathWithEnds S.G (Q ε) z (t (c ε)) ∧
      V(Q ε) ∩ S.Ω.bar ⊆ {z, t (c ε)} ∧ V(Q ε) \ {z} ⊆ V(R.left i)) ∧
    ∀ ε δ, Disjoint V(L ε) V(Q δ)

/-- A spoke avoiding a perimeter path can be bracketed using either end
of that path as the source of the exit. The other gates along the
perimeter may be internal vertices of the chosen path. -/
theorem OrderedMinimumBumpRegions.ordered_longitude_choices_of_perimeter_spoke {k r n : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) {t : Fin n → V} {z w : V}
    {l c u : Fin n} {P Q : Graph V E}
    (hl : l < c) (hu : c < u) (hroots : ∀ j ∈ ({l, c, u} : Set (Fin n)), t j ∈ R.roots i)
    (hP : IsGraphPathWithEnds (R.left i) P (t l) (t u))
    (hPbar : V(P) ∩ T.Ω.bar ⊆ {t l, t u})
    (hwK : w ∈ V(R.left i) ∩ V(R.right i)) (hwP : w ∈ V(P)) (hwbar : w ∉ T.Ω.bar)
    (hc : t c ≠ z) (hQ : IsGraphPathWithEnds S.G Q z (t c))
    (hQbar : V(Q) ∩ S.Ω.bar ⊆ {z, t c}) (hQi : V(Q) \ {z} ⊆ V(R.left i))
    (hPQ : Disjoint V(P) V(Q)) : R.HasOrderedLongitudeChoices i S t z := by
  have hhit : (V(P) ∩ ({w} : Set V)).Nonempty := ⟨w, hwP, rfl⟩
  obtain ⟨v, ⟨_, hv⟩, L, hLP, hL, _, hLt⟩ := hP.exists_first_hit hhit
  have he : v = w := hv
  subst v
  obtain ⟨v, ⟨_, hv⟩, H, hHP, hH, _, hHt⟩ := hP.symm.exists_first_hit hhit
  have he : v = w := hv
  subst v
  let a (ε : Bool) := if ε then l else u
  let F (ε : Bool) := if ε then L else H
  refine ⟨w, hwK, hwbar, a, fun _ => c, F, fun _ => Q, ?_, ?_⟩
  · have hcl := hroots c (Or.inr (Or.inl rfl))
    have hll := hroots l (Or.inl rfl)
    have huu := hroots u (Or.inr (Or.inr rfl))
    intro ε
    cases ε
    · refine ⟨hH.mono hP.le, huu, ?_, hu, hcl, hc, hQ, hQbar, hQi⟩
      rintro v ⟨hv, hvB⟩
      rcases hPbar ⟨hHP.vertexSet_mono hv, hvB⟩ with he | he
      · exact Or.inr (he.trans (hHt (he ▸ hv)).symm)
      · exact Or.inl he
    · refine ⟨hL.mono hP.le, hll, ?_, hl, hcl, hc, hQ, hQbar, hQi⟩
      rintro v ⟨hv, hvB⟩
      rcases hPbar ⟨hLP.vertexSet_mono hv, hvB⟩ with he | he
      · exact Or.inl he
      · exact Or.inr (he.trans (hLt (he ▸ hv)).symm)
  · intro ε _
    cases ε
    · exact hPQ.mono_left hHP.vertexSet_mono
    · exact hPQ.mono_left hLP.vertexSet_mono

/-- First contact fixes the exterior path before the inward choice is made. -/
theorem OrderedMinimumBumpRegions.windmill_or_fan_of_ordered_longitude_choices
    {k r n q d : ℕ} (R : OrderedMinimumBumpRegions T k r)
    {Z : Set V} (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) {z : V} (hz : z ∈ Z)
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hq : 102 * ((34 * d + 101) * (2 * d)) < q) (hr : 3 * q + Z.ncard + 1 ≤ r)
    (hRdis : Pairwise fun i j => Disjoint V(R.left i) V(R.left j))
    (hlink : ∀ j w, w ∈ V(R.left j) ∩ V(R.right j) → ∃ c ∈ R.roots j, ∃ F ≤ R.left j,
      IsGraphPathWithEnds T.G F w c ∧ V(F) ∩ T.Ω.bar ⊆ {w, c})
    (hdata : ∀ i, R.HasOrderedLongitudeChoices i S t z) :
    (∃ m, 18 ≤ m ∧ ∃ (u c v : Fin m → V) (P Q : Fin m → Graph V E),
      IsWindmill S z u c v P Q) ∨ HasFan S 102 := by
  classical
  obtain ⟨e, l, u, hI, hId⟩ := R.select_full_boundary_intervals hZ hΩ ht.clockwise_t ht.range_t hr
  unfold HasOrderedLongitudeChoices at hdata
  choose w hwK hw a' c' L' Q' hdata' hLQ using hdata
  let a (ε : Bool) (i : Fin r) := a' i ε
  let c (ε : Bool) (i : Fin r) := c' i ε
  let L (ε : Bool) (i : Fin r) := L' i ε
  let Q (ε : Bool) (i : Fin r) := Q' i ε
  have hL (ε : Bool) (i : Fin r) := (hdata' i ε).1
  have hLa (ε : Bool) (i : Fin r) := (hdata' i ε).2.1
  have hLb (ε : Bool) (i : Fin r) := (hdata' i ε).2.2.1
  have horder (ε : Bool) (i : Fin r) := (hdata' i ε).2.2.2.1
  have hQ (ε : Bool) (i : Fin r) := (hdata' i ε).2.2.2.2
  have exits (i : Fin (3 * q)) := R.exit_from_interface_with_first_contact Set.univ
    (fun _ _ _ _ h => hRdis h) (fun j _ w hw => hlink j w hw) (Set.mem_univ (e i))
    (hwK (e i)) (hw (e i))
  choose b hb M hM hMA hMb K hK havoid using exits
  let P (ε : Bool) (i : Fin (3 * q)) := subgraphUnion T.G (L ε (e i)) (M i)
  have hP (ε : Bool) (i : Fin (3 * q)) :=
    R.add_cap_path_to_exit (hL ε (e i)) (hLa ε (e i)) (hLb ε (e i)) (hw (e i)) (hb i) (hM i) (hMA i) (hMb i)
  have hPV (ε : Bool) (i : Fin (3 * q)) : V(P ε i) = V(L ε (e i)) ∪ V(M i) :=
    vertexSet_subgraphUnion _ _ _
  let f (i : Fin (3 * q)) := if h : ∃ j, e j ∈ K i then h.choose else i
  have hf {i j : Fin (3 * q)} (hj : e j ∈ K i) : f i = j := by
    have h : ∃ k, e k ∈ K i := ⟨j, hj⟩
    rw [show f i = h.choose from dite_eq_left h]
    exact e.injective (Finset.card_le_one.mp (hK i) _ h.choose_spec _ hj)
  obtain ⟨I, _, hcard, hsel⟩ := exists_subfamily_avoiding_contacts f Finset.univ
  have hIq : q ≤ I.card := by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.mul_le_mul_left_iff (by decide : 0 < 3)] using hcard
  have a_in (i : Fin (3 * q)) (ε : Bool) : a ε (e i) ∈ Icc (l i) (u i) := by
    obtain ⟨j, hj, he⟩ := (hI i).2 ▸ hLa ε (e i)
    exact (show j = a ε (e i) from ht.injective_t he) ▸ hj
  have c_in (i : Fin (3 * q)) (ε : Bool) : c ε (e i) ∈ Icc (l i) (u i) := by
    obtain ⟨j, hj, he⟩ := (hI i).2 ▸ (hQ ε (e i)).1
    exact (show j = c ε (e i) from ht.injective_t he) ▸ hj
  have ha_inj : Function.Injective (a true ∘ e) := by
    intro i j he
    by_contra h
    change a true (e i) = a true (e j) at he
    exact Set.disjoint_left.mp (hId h) (a_in i true) (he.symm ▸ a_in j true)
  let J := I.image (a true ∘ e)
  have hJq : q ≤ J.card := by
    rwa [Finset.card_image_of_injective _ ha_inj]
  let rank := J.orderEmbOfCardLe hJq
  have pick (i : Fin q) : ∃ j ∈ I, a true (e j) = rank i :=
    Finset.mem_image.mp (J.orderEmbOfCardLe_mem hJq i)
  choose g hg hga using pick
  have hginj : Function.Injective g := fun i j he => rank.injective
    ((hga i).symm.trans ((congrArg (a true ∘ e) he).trans (hga j)))
  have before {i j : Fin q} (hij : i < j) : u (g i) < l (g j) := by
    have hlt := rank.strictMono hij
    rw [← hga i, ← hga j] at hlt
    have hdij := Set.disjoint_left.mp (hId (hginj.ne hij.ne))
    by_contra! h
    rcases le_total (l (g i)) (l (g j)) with h' | h'
    · exact hdij ⟨h', h⟩ ⟨le_rfl, (hI _).1⟩
    · exact hdij ⟨le_rfl, (hI _).1⟩ ⟨h', (a_in _ true).1.trans (hlt.le.trans (a_in _ true).2)⟩
  have exists_end (i : Fin (3 * q)) : ∃ j, t j = b i :=
    (show b i ∈ range t from ht.range_t.symm ▸ hΩ.bar_subset (hb i).1)
  choose j hj using exists_end
  have exit (i : Fin (3 * q)) : j i < c false (e i) ∨ c true (e i) < j i := by
    have hout : j i ∉ Icc (l i) (u i) := fun h => (hb i).2 ((hI i).2.symm ▸ ⟨_, h, hj i⟩)
    by_cases h : j i < l i
    · exact Or.inl (h.trans_le (c_in i false).1)
    · exact Or.inr ((c_in i true).2.trans_lt (lt_of_not_ge fun h' => hout ⟨le_of_not_gt h, h'⟩))
  have avoid {i j : Fin q} (hne : i ≠ j) (ε : Bool) :
      Disjoint V(P ε (g i)) V(R.left (e (g j))) := by
    have hnot : e (g j) ∉ K (g i) :=
      fun hh => hsel _ (hg i) _ (hg j) (hginj.ne hne) (hf hh)
    have hne' := e.injective.ne (hginj.ne hne)
    rw [hPV, disjoint_union_left]
    exact ⟨(hRdis hne').mono_left (hL ε (e (g i))).le.vertexSet_mono,
      havoid (g i) _ (Set.mem_univ _) hne'.symm hnot⟩
  have clean (ε δ : Bool) (i j : Fin q) : Disjoint V(P ε (g i)) V(Q δ (e (g j))) := by
    refine Set.disjoint_left.mpr fun v hvP hvQ => ?_
    have hvz : v ≠ z := fun he =>
      (show v ∉ Z from (hTG ▸ (hP ε (g i)).1.1.1.le.vertexSet_mono hvP :
        v ∈ V(deleteVertices S.G Z)).2) (he.symm ▸ hz)
    have hvA := (hQ δ (e (g j))).2.2.2.2 ⟨hvQ, hvz⟩
    by_cases h : i = j
    · subst j
      exact Set.disjoint_left.mp (hLQ _ ε δ) ((hP ε _).2 ▸ ⟨hvP, hvA⟩) hvQ
    · exact Set.disjoint_left.mp (avoid h ε) hvP hvA
  have transfer (i j : Fin q) (hne : i ≠ j)
      (hd : Disjoint V(P true (g i)) V(P true (g j))) (ε δ : Bool) :
      Disjoint V(P ε (g i)) V(P δ (g j)) := by
    refine Set.disjoint_left.mpr fun v hv hw => ?_
    by_cases hvi : v ∈ V(L ε (e (g i)))
    · exact Set.disjoint_left.mp (avoid hne.symm δ) hw ((hL ε _).le.vertexSet_mono hvi)
    by_cases hvj : v ∈ V(L δ (e (g j)))
    · exact Set.disjoint_left.mp (avoid hne ε) hv ((hL δ _).le.vertexSet_mono hvj)
    have hi : v ∈ V(L ε (e (g i))) ∪ V(M (g i)) := hPV ε (g i) ▸ hv
    have hj : v ∈ V(L δ (e (g j))) ∪ V(M (g j)) := hPV δ (g j) ▸ hw
    have hi' : v ∈ V(L true (e (g i))) ∪ V(M (g i)) := Or.inr (hi.resolve_left hvi)
    have hj' : v ∈ V(L true (e (g j))) ∪ V(M (g j)) := Or.inr (hj.resolve_left hvj)
    exact Set.disjoint_left.mp hd ((hPV true (g i)).symm ▸ hi') ((hPV true (g j)).symm ▸ hj')
  exact windmill_or_fan_of_ordered_exit_choices ht hd hq
    (fun ε i => a ε (e (g i))) (fun ε i => c ε (e (g i))) (j ∘ g)
    (fun ε i => P ε (g i)) (fun ε i => Q ε (e (g i))) (hZ hz)
    (fun i => ⟨horder false (e (g i)), horder true (e (g i))⟩)
    (fun i j hij => (c_in (g i) true).2.trans_lt ((before hij).trans_le (a_in (g j) true).1))
    (fun i => exit (g i))
    (fun ε i => hj (g i) ▸ bump_in_original_society hTG hΩ (hP ε (g i)).1)
    (fun ε i => ⟨(hQ ε _).2.1, (hQ ε _).2.2.1, (hQ ε _).2.2.2.1⟩) clean transfer
    (fun i j h ε δ => (hRdis (e.injective.ne (hginj.ne h))).mono
      (hQ ε _).2.2.2.2 (hQ δ _).2.2.2.2)

/-- For disjoint caps, two available spokes per longitude give a windmill or a fan.
First contacts are discarded before selecting the spoke bracketed by each exit. -/
theorem OrderedMinimumBumpRegions.windmill_or_fan_of_two_sided_longitudes
    {k r n q d : ℕ} (R : OrderedMinimumBumpRegions T k r)
    {Z : Set V} (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) {z : V} (hz : z ∈ Z)
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hq : 102 * ((34 * d + 101) * (2 * d)) < q) (hr : 3 * q + Z.ncard + 1 ≤ r)
    (hRdis : Pairwise fun i j => Disjoint V(R.left i) V(R.left j))
    (hlink : ∀ j w, w ∈ V(R.left j) ∩ V(R.right j) → ∃ c ∈ R.roots j, ∃ F ≤ R.left j,
      IsGraphPathWithEnds T.G F w c ∧ V(F) ∩ T.Ω.bar ⊆ {w, c})
    (hdata : ∀ i, R.HasTwoSidedLongitude i S t z) :
    (∃ m, 18 ≤ m ∧ ∃ (u c v : Fin m → V) (P Q : Fin m → Graph V E),
      IsWindmill S z u c v P Q) ∨ HasFan S 102 := by
  apply R.windmill_or_fan_of_ordered_longitude_choices hZ hTG hΩ hz ht hd hq hr hRdis hlink
  intro i
  obtain ⟨a, w, L, c, Q, hL, hw, hl, hr, hQ⟩ := hdata i
  obtain ⟨_, ha, _, hLbar⟩ := path_to_region_interface R i hL
  refine ⟨w, hL.right_mem_Y, hw, fun _ => a, c, fun _ => L, Q, ?_, fun _ δ => (hQ δ).2.2.2.2.2⟩
  intro ε
  refine ⟨hL.1, ha, hLbar, ?_, (hQ ε).1, (hQ ε).2.1, (hQ ε).2.2.1, (hQ ε).2.2.2.1,
    (hQ ε).2.2.2.2.1⟩
  cases ε
  · exact hl
  · exact hr

/-- Large configurations from two-sided longitudes classify a nested society. -/
theorem OrderedMinimumBumpRegions.nearlyRural_or_obstruction_of_two_sided_longitudes
    {k r s n q d : ℕ} (R : OrderedMinimumBumpRegions T k r)
    (hs : 8 ≤ s) (hn : IsNestedSociety S s) (hc : S.IsKConnected 6)
    {Z : Set V} (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) {z : V} (hz : z ∈ Z)
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hq : 102 * ((34 * d + 101) * (2 * d)) < q) (hr : 3 * q + Z.ncard + 1 ≤ r)
    (hRdis : Pairwise fun i j => Disjoint V(R.left i) V(R.left j))
    (hlink : ∀ j w, w ∈ V(R.left j) ∩ V(R.right j) → ∃ c ∈ R.roots j, ∃ F ≤ R.left j,
      IsGraphPathWithEnds T.G F w c ∧ V(F) ∩ T.Ω.bar ⊆ {w, c})
    (hdata : ∀ i, R.HasTwoSidedLongitude i S t z) :
    IsNearlyRural S ∨ HasSocietyObstruction S := by
  rcases R.windmill_or_fan_of_two_sided_longitudes hZ hTG hΩ hz ht hd hq hr hRdis hlink hdata with
    ⟨_, hm, _, _, _, _, _, hw⟩ | ⟨_, _, _, _, _, _, hf⟩
  · exact nearlyRural_or_obstruction_of_large_windmill hw (fun j hj => hc j (by omega)) hm
  · exact nearlyRural_or_obstruction_of_large_nested_fan hs hn hc hf

/-- An interface vertex gives an exiting bump disjoint from all
the spokes. At the first other region it reaches, the bump can finish
along that region's interior linkage. -/
theorem OrderedMinimumBumpRegions.exiting_bump_avoiding_spokes {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) {Z : Set V}
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    {z : V} (hz : z ∈ Z) (J : Set (Fin r)) (Q : Fin r → Graph V E)
    (hQ : ∀ j ∈ J, V(Q j) \ {z} ⊆ V(R.left j) \ V(R.right j))
    (hlink : ∀ j ∈ J, ∀ w ∈ V(R.left j) ∩ V(R.right j),
      ∃ (a : V) (P : Graph V E), IsFromToPathWithEnds (R.left j) P (R.roots j)
          (V(R.left j) ∩ V(R.right j)) a w ∧ Disjoint V(P) V(Q j))
    {i : Fin r} (hi : i ∈ J) {w : V} (hw : w ∈ V(R.left i) ∩ V(R.right i)) :
    ∃ a ∈ R.roots i, ∃ b ∉ R.roots i, ∃ P, IsBump S P a b ∧ P ≤ T.G ∧
      ∀ j ∈ J, Disjoint V(P) V(Q j) := by
  classical
  have hzT : z ∉ V(T.G) := hTG ▸ fun h => h.2 hz
  have disjointOther {l j : Fin r} (hlj : l ≠ j) (hj : j ∈ J)
      {P : Graph V E} (hPT : P ≤ T.G) (hPl : V(P) ⊆ V(R.left l)) :
      Disjoint V(P) V(Q j) := by
    refine Set.disjoint_left.mpr fun v hv hq => ?_
    have hvz : v ≠ z := fun he => hzT (he ▸ hPT.vertexSet_mono hv)
    exact (hQ j hj ⟨hq, hvz⟩).2 (R.left_vertices_in_other_right hlj (hPl hv))
  let Y := T.Ω.bar \ R.roots i
  let U : Society V E := ⟨T.G, T.Ω.restrict Y sdiff_subset, T.finite_V, T.finite_E,
    (T.Ω.restrict_bar sdiff_subset).symm ▸ sdiff_subset.trans T.bar_subset⟩
  have hU : U.Ω.bar = Y := T.Ω.restrict_bar sdiff_subset
  let D := Y ∪ ⋃ j : {j // j ∈ J ∧ j ≠ i}, V(R.left j.val)
  obtain ⟨f, L, hL, _⟩ := exterior_linkage_of_minimum_separation
    (U := U) (R.separation i) (R.roots_left i) (R.complement_right i) hU.symm.subset (R.minimum i)
  have hwD : w ∈ V(R.left i) ∩ (V(R.right i) ∪ U.Ω.bar) := ⟨hw.1, Or.inl hw.2⟩
  let N := L w
  have hN := (hL w hwD).2.1
  have hNA := (hL w hwD).2.2
  obtain ⟨b, ⟨_, hbD⟩, M, hMN, hm, hMD, _⟩ :=
    hN.exists_first_hit (show (V(N) ∩ D).Nonempty from
      ⟨f w, hN.right_mem, Or.inl (hU ▸ (hL w hwD).1)⟩)
  have hM := hm.mono hN.le
  have hfirst {v : V} (hv : v ∈ V(M)) (hvD : v ∈ D) : v = b :=
    mem_singleton_iff.mp (hMD ▸ ⟨hv, hvD⟩)
  have hMleft {v : V} (hv : v ∈ V(M)) (hvA : v ∈ V(R.left i)) : v = w :=
    mem_singleton_iff.mp (hNA ▸ ⟨hMN.vertexSet_mono hv, hvA⟩)
  have start : ∃ a ∈ R.roots i, ∃ P, IsGraphPathWithEnds T.G P a w ∧
      V(P) ⊆ V(R.left i) ∧ V(P) ∩ T.Ω.bar ⊆ {a, w} ∧ Disjoint V(P) V(Q i) ∧
      (w ∈ R.roots i → w = a) := by
    by_cases hwi : w ∈ R.roots i
    · let P := walkSubgraph (GraphWalk.nil (T.bar_subset (R.roots_boundary i hwi)))
      have hPv : V(P) = {w} := by simp [P, vertexSet_walkSubgraph, GraphWalk.support]
      refine ⟨w, hwi, P, isGraphPathWithEnds_walkSubgraph (List.nodup_singleton w), ?_, ?_, ?_,
        fun _ => rfl⟩
      · rw [hPv]
        exact singleton_subset_iff.mpr hw.1
      · rw [hPv]
        exact inter_subset_left.trans (by simp)
      · rw [hPv, disjoint_singleton_left]
        intro h
        have hwz : w ≠ z := fun he => hzT (he ▸ (R.separation i).1.vertexSet_mono hw.1)
        exact (hQ i hi ⟨h, hwz⟩).2 hw.2
    · obtain ⟨a, P, hp, hPQ⟩ := hlink i hi w hw
      obtain ⟨hP, ha, _, hPbar⟩ := path_to_region_interface R i hp
      exact ⟨a, ha, P, hP, hp.1.le.vertexSet_mono, hPbar, hPQ, fun h => (hwi h).elim⟩
  obtain ⟨a, ha, P, hP, hPl, hPbar, hPQ, hwa⟩ := start
  have hPM : V(P) ∩ V(M) = {w} :=
    subset_antisymm (fun v hv => hMleft hv.2 (hPl hv.1))
      (singleton_subset_iff.mpr ⟨hP.right_mem, hM.left_mem⟩)
  let C := subgraphUnion T.G P M
  have hC := hP.subgraphUnion hM hPM
  have hCv : V(C) = V(P) ∪ V(M) := vertexSet_subgraphUnion _ _ _
  have hMb {v : V} (hv : v ∈ V(M)) (hvbar : v ∈ T.Ω.bar) :
      v ∈ ({a, b} : Set V) := by
    by_cases hvi : v ∈ R.roots i
    · have he := hMleft hv (R.roots_left i hvi)
      exact Or.inl (he.trans (hwa (he ▸ hvi)))
    · exact Or.inr (hfirst hv (Or.inl ⟨hvbar, hvi⟩))
  have hCbar : V(C) ∩ T.Ω.bar ⊆ {a, b} := by
    rw [hCv]
    rintro v ⟨hv | hv, hvbar⟩
    · rcases hPbar ⟨hv, hvbar⟩ with he | he
      · exact Or.inl he
      · exact he.symm ▸ hMb hM.left_mem (he ▸ hvbar)
    · exact hMb hv hvbar
  have hCQ (j : Fin r) (hj : j ∈ J) : Disjoint V(C) V(Q j) := by
    rw [hCv, disjoint_union_left]
    refine ⟨?_, ?_⟩
    · by_cases he : i = j
      · exact he ▸ hPQ
      · exact disjointOther he hj hP.le hPl
    · apply Set.disjoint_left.mpr
      intro v hv hq
      have hvz : v ≠ z := fun he => hzT (he ▸ hM.le.vertexSet_mono hv)
      have hstrict := hQ j hj ⟨hq, hvz⟩
      by_cases he : j = i
      · subst j
        exact hstrict.2 ((hMleft hv hstrict.1).symm ▸ hw.2)
      · let j' : {j // j ∈ J ∧ j ≠ i} := ⟨j, hj, he⟩
        have hvb := hfirst hv (Or.inr (mem_iUnion.mpr ⟨j', hstrict.1⟩))
        have hsep : ∃ x, x ∈ V(M) ∧ x ∈ V(R.left j) ∩ V(R.right j) :=
          exists_mem_inter_of_isGraphPathWithEnds (R.separation j) hM.symm
            (hvb ▸ hstrict.1) (R.left_vertices_in_other_right (Ne.symm he) hw.1)
        obtain ⟨x, hx, hxj⟩ := hsep
        have hxb := hfirst hx (Or.inr (mem_iUnion.mpr ⟨j', hxj.1⟩))
        exact hstrict.2 (hvb.symm ▸ hxb ▸ hxj.2)
  by_cases hbY : b ∈ Y
  · exact ⟨a, ha, b, hbY.2, C, bump_in_original_society hTG hΩ
      ⟨⟨hC, fun he => hbY.2 (he ▸ ha), R.roots_boundary i ha, hbY.1⟩, hCbar⟩, hC.le, hCQ⟩
  obtain ⟨j, hbj⟩ := mem_iUnion.mp (hbD.resolve_left hbY)
  have hjb {v : V} (hv : v ∈ V(M)) (hvj : v ∈ V(R.left j.val)) : v = b :=
    hfirst hv (Or.inr (mem_iUnion.mpr ⟨j, hvj⟩))
  obtain ⟨v, hvM, hvj⟩ := exists_mem_inter_of_isGraphPathWithEnds (R.separation j.val) hM.symm hbj
    (R.left_vertices_in_other_right (Ne.symm j.property.2) hw.1)
  have hbK : b ∈ V(R.left j.val) ∩ V(R.right j.val) := hjb hvM hvj.1 ▸ hvj
  obtain ⟨c, F, hf, hFQ⟩ := hlink j.val j.property.1 b hbK
  obtain ⟨hF, hc, hFstrict, hFbar⟩ := path_to_region_interface R j.val hf
  have hCF : V(C) ∩ V(F) = {b} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hC.right_mem, hF.right_mem⟩)
    rw [hCv]
    rintro v ⟨hv | hv, hvF⟩
    · by_contra hne
      exact (hFstrict ⟨hvF, hne⟩).2
        (R.left_vertices_in_other_right (Ne.symm j.property.2) (hPl hv))
    · exact hjb hv (hf.1.le.vertexSet_mono hvF)
  let B := subgraphUnion T.G C F
  have hB := hC.subgraphUnion hF.symm hCF
  have hBc : c ∉ R.roots i :=
    fun hi' => Set.disjoint_left.mp (R.disjoint_roots j.property.2) hc hi'
  have hba (hbbar : b ∈ T.Ω.bar) : b = a := by
    have hbi : b ∈ R.roots i := by_contra fun hn => hbY ⟨hbbar, hn⟩
    have he := hMleft hM.right_mem (R.roots_left i hbi)
    exact he.trans (hwa (he ▸ hbi))
  refine ⟨a, ha, c, hBc, B, bump_in_original_society hTG hΩ
    ⟨⟨hB, fun he => hBc (he ▸ ha), R.roots_boundary i ha, R.roots_boundary j.val hc⟩, ?_⟩, hB.le, ?_⟩
  · rw [vertexSet_subgraphUnion]
    rintro v ⟨hv | hv, hvbar⟩
    · rcases hCbar ⟨hv, hvbar⟩ with he | he
      · exact Or.inl he
      · exact Or.inl (he.trans (hba (he ▸ hvbar)))
    · rcases hFbar ⟨hv, hvbar⟩ with he | he
      · exact Or.inr he
      · exact Or.inl (he.trans (hba (he ▸ hvbar)))
  · intro l hl
    rw [vertexSet_subgraphUnion, disjoint_union_left]
    refine ⟨hCQ l hl, ?_⟩
    by_cases he : j.val = l
    · exact he ▸ hFQ
    · exact disjointOther he hl hF.le hf.1.le.vertexSet_mono

/-- Regions sharing an attachment and having nonempty interfaces give
simultaneous spokes and exiting bumps. Every bump avoids every spoke.
Each spoke, away from its hub, stays in the strict interior of its region. -/
theorem OrderedMinimumBumpRegions.exiting_bumps_and_spokes {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) {Z : Set V}
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    {z : V} (hz : z ∈ Z) (J : Set (Fin r))
    (hattach : ∀ i ∈ J, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (hinterface : ∀ i ∈ J, (V(R.left i) ∩ V(R.right i)).Nonempty) :
    ∃ (a b c : Fin r → V) (P Q : Fin r → Graph V E),
      (∀ i ∈ J, a i ∈ R.roots i ∧ b i ∉ R.roots i ∧ c i ∈ R.roots i ∧
        IsBump S (P i) (a i) (b i) ∧ P i ≤ T.G ∧ IsGraphPathWithEnds S.G (Q i) z (c i) ∧
        V(Q i) ∩ S.Ω.bar ⊆ {z, c i} ∧ V(Q i) \ {z} ⊆ V(R.left i) \ V(R.right i)) ∧
      (∀ i ∈ J, ∀ j ∈ J, Disjoint V(P i) V(Q j)) ∧
      J.Pairwise (fun i j => Disjoint (V(Q i) \ {z}) (V(Q j) \ {z})) := by
  classical
  have spokes (i : J) := R.spoke_and_interface_linkage i.val hTG hΩ (hattach i.val i.property)
  choose c Q L hc hQ hQbar hQloc hlink _ using spokes
  let Q' (i : Fin r) := if hi : i ∈ J then Q ⟨i, hi⟩ else T.G
  have hQ' (i : J) : Q' i.val = Q i := dite_eq_left i.property
  have hloc (i : Fin r) (hi : i ∈ J) : V(Q' i) \ {z} ⊆ V(R.left i) \ V(R.right i) :=
    hQ' ⟨i, hi⟩ ▸ hQloc ⟨i, hi⟩
  have hex (i : J) : ∃ a ∈ R.roots i.val, ∃ b ∉ R.roots i.val, ∃ P,
      IsBump S P a b ∧ P ≤ T.G ∧ ∀ j ∈ J, Disjoint V(P) V(Q' j) := by
    obtain ⟨w, hw⟩ := hinterface i.val i.property
    refine R.exiting_bump_avoiding_spokes hTG hΩ hz J Q' hloc ?_ i.property hw
    intro j hj v hv
    obtain ⟨⟨a, hL⟩, hd⟩ := hlink ⟨j, hj⟩ v hv
    exact ⟨a, L ⟨j, hj⟩ v, hL.2, hQ' ⟨j, hj⟩ ▸ hd.symm⟩
  choose a ha b hb P hP hPT hd using hex
  let extend {α : Type} (f : J → α) (x : α) (i : Fin r) :=
    if hi : i ∈ J then f ⟨i, hi⟩ else x
  have ext_apply {α : Type} (f : J → α) (x : α) (i : J) : extend f x i.val = f i :=
    dite_eq_left i.property
  refine ⟨extend a z, extend b z, extend c z, extend P T.G, Q', ?_, ?_, ?_⟩
  · intro i hi
    let j : J := ⟨i, hi⟩
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ V(Q' j.val) \ {z} ⊆ _
    rw [ext_apply a z j, ext_apply b z j, ext_apply c z j, ext_apply P T.G j, hQ' j]
    exact ⟨ha j, hb j, hc j, hP j, hPT j, hQ j, hQbar j, hQloc j⟩
  · intro i hi j hj
    exact ext_apply P T.G ⟨i, hi⟩ ▸ hd ⟨i, hi⟩ j hj
  · intro i hi j hj hne
    exact (R.disjoint_interiors hne).mono (hloc i hi) (hloc j hj)

private theorem OrderedMinimumBumpRegions.clockwise_selected_roots {k r m : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (e : Fin m ↪o Fin r)
    (f : Fin m → V) (hf : ∀ i, f i ∈ R.roots (e i)) :
    T.Ω.IsClockwiseSeq (List.ofFn f) := by
  classical
  choose g hg using R.roots_nonempty
  let a := Function.extend e f g
  have ha (i : Fin m) : a (e i) = f i := e.injective.extend_apply f g i
  have hab (j : Fin r) : a j ∈ R.roots j := by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [ha]
      exact hf i
    · rw [show a j = g j from Function.extend_apply' f g j hj]
      exact hg j
  have hcw := clockwise_sublist_of_strictMono (R.clockwise a hab) e.strictMono
  rwa [show a ∘ e = f from funext ha] at hcw

/-- A shared interface vertex and a shared attachment are the two hubs of
a fan. The arms use only the strict interiors away from their hubs. -/
theorem OrderedMinimumBumpRegions.fan_of_common_interface
    {k r : ℕ} (R : OrderedMinimumBumpRegions T k r) (e : Fin 102 ↪o Fin r)
    {Z : Set V} (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    {z w : V} (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z)
    (hw : ∀ i, w ∈ V(R.left (e i)) ∩ V(R.right (e i)))
    (hwr : ∀ i, w ∉ R.roots (e i)) : HasFan S 102 := by
  classical
  have hTS : T.G ≤ S.G := hTG ▸ deleteVertices_le _ _
  have hzZ := (hz 0).1
  have hT {v : V} (hv : v ∈ V(T.G)) : v ∉ Z :=
    (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hv).2
  have hzT : z ∉ V(T.G) := fun h => hT h hzZ
  have hzw : z ≠ w := fun h => hzT (h.symm ▸ (R.separation (e 0)).1.vertexSet_mono (hw 0).1)
  have arms (i : Fin 102) :
      ∃ a b P Q, a ∈ R.roots (e i) ∧ b ∈ R.roots (e i) ∧
        IsGraphPathWithEnds S.G P z a ∧ IsGraphPathWithEnds S.G Q w b ∧
        V(P) \ {z} ⊆ V(R.left (e i)) \ V(R.right (e i)) ∧
        V(Q) \ {w} ⊆ V(R.left (e i)) \ V(R.right (e i)) ∧
        V(P) ∩ S.Ω.bar ⊆ {z, a} ∧ V(Q) ∩ S.Ω.bar ⊆ {w, b} := by
    obtain ⟨a, P, F, ha, hP, hPbar, hPint, hF, _⟩ := R.spoke_and_interface_linkage
      (e i) hTG hΩ (hz i)
    obtain ⟨⟨b, _, hF⟩, _⟩ := hF w (hw i)
    obtain ⟨hQ, hb, hQint, hQbar⟩ := path_to_region_interface R (e i) hF
    refine ⟨a, b, P, F w, ha, hb, hP, (hQ.mono hTS).symm, hPint, hQint, hPbar, ?_⟩
    rintro v ⟨hv, hvbar⟩
    have hvT : v ∈ T.Ω.bar := hΩ.1.symm ▸ ⟨hvbar, hT (hQ.le.vertexSet_mono hv)⟩
    simpa only [pair_comm] using hQbar ⟨hv, hvT⟩
  choose a b P Q ha hb hP hQ hPint hQint hPbar hQbar using arms
  have hloc (i : Fin 102) : V(R.left (e i)) \ V(R.right (e i)) ⊆ V(S.G) \ ({z, w} : Set V) := by
    rintro v ⟨hv, hvR⟩
    have hvT := (R.separation (e i)).1.vertexSet_mono hv
    refine ⟨hTS.vertexSet_mono hvT, ?_⟩
    rintro (rfl | rfl)
    · exact hzT hvT
    · exact hvR (hw i).2
  have hfeet {i : Fin 102} {v : V} (hv : v ∈ R.roots (e i)) : v ∉ ({z, w} : Set V) := by
    rintro (rfl | rfl)
    · exact hzT (T.bar_subset (R.roots_boundary (e i) hv))
    · exact hwr i hv
  refine ⟨z, w, a, b, P, Q, hzw, ?_, ?_, ?_⟩
  · intro f hf
    have hf' (i : Fin 102) : f i ∈ R.roots (e i) :=
      (hf i).elim (fun he => he.symm ▸ ha i) (fun he => he.symm ▸ hb i)
    exact (hΩ.isClockwiseSeq_iff.mp (R.clockwise_selected_roots e f hf')).2
  · exact fun i => ⟨hP i, hQ i, (hPint i).trans (hloc i), (hQint i).trans (hloc i),
      hPbar i, hQbar i, hfeet (ha i), hfeet (hb i)⟩
  · have grow (i : Fin 102) : (V(P i) ∪ V(Q i)) \ ({z, w} : Set V) ⊆
        V(R.left (e i)) \ V(R.right (e i)) := by
      rintro v ⟨hv | hv, hne⟩
      · exact hPint i ⟨hv, fun h => hne (Or.inl h)⟩
      · exact hQint i ⟨hv, fun h => hne (Or.inr h)⟩
    exact fun i j hij => (R.disjoint_interiors (e.injective.ne hij)).mono (grow i) (grow j)

/-- The fan from a shared interface classifies a nested society. -/
theorem OrderedMinimumBumpRegions.nearlyRural_or_obstruction_of_common_interface
    {k r s : ℕ} (R : OrderedMinimumBumpRegions T k r) (e : Fin 102 ↪o Fin r)
    (hs : 8 ≤ s) (hc : S.IsKConnected 6) (hn : IsNestedSociety S s)
    {Z : Set V} (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    {z w : V} (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z)
    (hw : ∀ i, w ∈ V(R.left (e i)) ∩ V(R.right (e i)))
    (hwr : ∀ i, w ∉ R.roots (e i)) : IsNearlyRural S ∨ HasSocietyObstruction S := by
  obtain ⟨_, _, _, _, _, _, hf⟩ := R.fan_of_common_interface e hTG hΩ hz hw hwr
  exact nearlyRural_or_obstruction_of_large_nested_fan hs hn hc hf

/-- With one common attachment, either a shared interface gives a fan or
one can keep a family whose full left sides are disjoint. -/
theorem OrderedMinimumBumpRegions.fan_or_disjoint_caps_of_common_attachment
    {k r m : ℕ} (R : OrderedMinimumBumpRegions T k r)
    {Z : Set V} (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    {z : V} (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (hm : intersectionSelectionBound k (m + 102 * k) ≤ r) :
    HasFan S 102 ∨
      ∃ e : Fin m ↪o Fin r, Pairwise fun i j => Disjoint V(R.left (e i)) V(R.left (e j)) := by
  classical
  let F (i : Fin r) := V(R.left i) ∩ V(R.right i)
  have hfin (i : Fin r) : (F i).Finite :=
    T.finite_V.subset (inter_subset_left.trans (R.separation i).1.vertexSet_mono)
  let C (i : Fin r) := (hfin i).toFinset
  have hsize (i : Fin r) (_ : i ∈ (Finset.univ : Finset (Fin r))) : (C i).card ≤ k := by
    rw [← ncard_coe_finset, Finite.coe_toFinset]
    exact R.order_le i
  obtain ⟨J, _, hJ, W, hW, hcap⟩ := select_with_bounded_intersections Finset.univ C hsize (by simpa using hm)
  let good := J.filter fun i => Disjoint (C i) W
  by_cases hg : m ≤ good.card
  · right
    let e := good.orderEmbOfCardLe hg
    have he (i : Fin m) : e i ∈ good := good.orderEmbOfCardLe_mem hg i
    refine ⟨e, fun i j hij => Set.disjoint_left.mpr fun v hv hv' => ?_⟩
    have hne := e.injective.ne hij
    have hvi : v ∈ C (e i) := (hfin _).mem_toFinset.mpr
      ⟨hv, R.left_vertices_in_other_right hne.symm hv'⟩
    have hvj : v ∈ C (e j) := (hfin _).mem_toFinset.mpr
      ⟨hv', R.left_vertices_in_other_right hne hv⟩
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp (he i)).2 hvi
      (hcap _ (Finset.mem_filter.mp (he i)).1 _ (Finset.mem_filter.mp (he j)).1 hne
        (Finset.mem_inter.mpr ⟨hvi, hvj⟩))
  · left
    let bad := J \ good
    have hbad : W.card * 102 < bad.card := by
      have h := Nat.mul_le_mul_right 102 hW
      rw [mul_comm k] at h
      change _ < (J \ good).card
      rw [Finset.card_sdiff_of_subset (show good ⊆ J from Finset.filter_subset _ _), hJ]
      omega
    have choose_w (i : Fin r) (hi : i ∈ bad) : ∃ w ∈ W, w ∈ C i := by
      obtain ⟨hiJ, hig⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨w, hwC, hwW⟩ := Finset.not_disjoint_iff.mp
        (fun h => hig (Finset.mem_filter.mpr ⟨hiJ, h⟩))
      exact ⟨w, hwW, hwC⟩
    let f (i : Fin r) := if hi : i ∈ bad then (choose_w i hi).choose else z
    have hf (i : Fin r) (hi : i ∈ bad) : f i ∈ W ∧ f i ∈ C i := by
      simpa only [f, dite_eq_left hi] using (choose_w i hi).choose_spec
    obtain ⟨w, _, hfiber⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun i hi => (hf i hi).1) hbad
    let Jw := bad.filter fun i => f i = w
    let remove := Jw.filter fun i => w ∈ R.roots i
    have hone : remove.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra hij
      exact Set.disjoint_left.mp (R.disjoint_roots hij)
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    let keep := Jw \ remove
    have hk : 102 ≤ keep.card := by
      change 102 ≤ (Jw \ remove).card
      rw [Finset.card_sdiff_of_subset (show remove ⊆ Jw from Finset.filter_subset _ _)]
      change 102 < Jw.card at hfiber
      omega
    let e := keep.orderEmbOfCardLe hk
    apply R.fan_of_common_interface e hTG hΩ (fun i => hz (e i))
    · intro i
      have hi := (Finset.mem_sdiff.mp (keep.orderEmbOfCardLe_mem hk i)).1
      obtain ⟨hiB, hiw⟩ := Finset.mem_filter.mp hi
      exact (hfin _).mem_toFinset.mp (hiw ▸ (hf _ hiB).2)
    · intro i h
      obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp (keep.orderEmbOfCardLe_mem hk i)
      exact hn (Finset.mem_filter.mpr ⟨hi, h⟩)

/-- A common attachment gives classification in the fan case. -/
theorem OrderedMinimumBumpRegions.classification_or_disjoint_caps_of_common_attachment
    {k r s m : ℕ} (R : OrderedMinimumBumpRegions T k r)
    (hs : 8 ≤ s) (hc : S.IsKConnected 6) (hn : IsNestedSociety S s)
    {Z : Set V} (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    {z : V} (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (hm : intersectionSelectionBound k (m + 102 * k) ≤ r) :
    (IsNearlyRural S ∨ HasSocietyObstruction S) ∨
      ∃ e : Fin m ↪o Fin r, Pairwise fun i j => Disjoint V(R.left (e i)) V(R.left (e j)) := by
  rcases R.fan_or_disjoint_caps_of_common_attachment hTG hΩ hz hm with ⟨_, _, _, _, _, _, hf⟩ | he
  · exact Or.inl (nearlyRural_or_obstruction_of_large_nested_fan hs hn hc hf)
  · exact Or.inr he

/-- Two-sided longitudes suffice in the common-attachment case. Shared
interfaces and interactions between exiting bumps and other caps are
handled before the windmill packing. -/
theorem OrderedMinimumBumpRegions.windmill_or_fan_of_many_two_sided_longitudes
    {k r n q d : ℕ} (R : OrderedMinimumBumpRegions T k r)
    {Z : Set V} (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) {z : V}
    (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hq : 102 * ((34 * d + 101) * (2 * d)) < q)
    (hr : intersectionSelectionBound k (3 * q + Z.ncard + 1 + 102 * k) ≤ r)
    (hlink : ∀ j w, w ∈ V(R.left j) ∩ V(R.right j) → ∃ c ∈ R.roots j, ∃ F ≤ R.left j,
      IsGraphPathWithEnds T.G F w c ∧ V(F) ∩ T.Ω.bar ⊆ {w, c})
    (hdata : ∀ i, R.HasTwoSidedLongitude i S t z) : (∃ m, 18 ≤ m ∧ ∃ (u c v : Fin m → V) (P Q : Fin m → Graph V E),
      IsWindmill S z u c v P Q) ∨ HasFan S 102 := by
  rcases R.fan_or_disjoint_caps_of_common_attachment hTG hΩ hz hr with h | ⟨e, he⟩
  · exact Or.inr h
  · have hpos : 0 < 3 * q + Z.ncard + 1 := Nat.zero_lt_succ _
    exact (R.select e).windmill_or_fan_of_two_sided_longitudes hZ hTG hΩ
      (hz (e ⟨0, hpos⟩)).1 ht hd hq le_rfl he (fun j => hlink (e j)) (fun i => hdata (e i))

/-- The configurations from a family of two-sided longitudes classify a nested society. -/
theorem OrderedMinimumBumpRegions.nearlyRural_or_obstruction_of_many_two_sided_longitudes
    {k r s n q d : ℕ} (R : OrderedMinimumBumpRegions T k r)
    (hs : 8 ≤ s) (hn : IsNestedSociety S s) (hc : S.IsKConnected 6)
    {Z : Set V} (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) {z : V}
    (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hq : 102 * ((34 * d + 101) * (2 * d)) < q)
    (hr : intersectionSelectionBound k (3 * q + Z.ncard + 1 + 102 * k) ≤ r)
    (hlink : ∀ j w, w ∈ V(R.left j) ∩ V(R.right j) → ∃ c ∈ R.roots j, ∃ F ≤ R.left j,
      IsGraphPathWithEnds T.G F w c ∧ V(F) ∩ T.Ω.bar ⊆ {w, c})
    (hdata : ∀ i, R.HasTwoSidedLongitude i S t z) : IsNearlyRural S ∨ HasSocietyObstruction S := by
  rcases R.windmill_or_fan_of_many_two_sided_longitudes hZ hTG hΩ hz ht hd hq hr hlink hdata with
    ⟨_, hm, _, _, _, _, _, hw⟩ | ⟨_, _, _, _, _, _, hf⟩
  · exact nearlyRural_or_obstruction_of_large_windmill hw (fun j hj => hc j (by omega)) hm
  · exact nearlyRural_or_obstruction_of_large_nested_fan hs hn hc hf

/-- Two-sided longitudes in the truncation suffice when the original society is nested. -/
theorem OrderedMinimumBumpRegions.classification_of_two_sided_longitudes_in_linked_truncation
    {U : Society V E} {N : Neighborhood V E} {k r s n q d : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (htr : IsPlanarTruncation S U N)
    (hlift : HasOrderedTruncationLinkage S U) (hs : 8 ≤ s) (hn : IsNestedSociety S s)
    (hc : S.IsKConnected 6) {Z : Set V} (hZ : Z ⊆ V(U.G)) (hTG : T.G = deleteVertices U.G Z)
    (hΩ : U.Ω.IsRestriction Zᶜ T.Ω) {z : V}
    (hz : ∀ i, z ∈ regionInteriorAttachments U (R.left i) (R.right i) Z)
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : U.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hq : 102 * ((34 * d + 101) * (2 * d)) < q)
    (hr : intersectionSelectionBound k (3 * q + Z.ncard + 1 + 102 * k) ≤ r)
    (hlink : ∀ j w, w ∈ V(R.left j) ∩ V(R.right j) → ∃ c ∈ R.roots j, ∃ F ≤ R.left j,
      IsGraphPathWithEnds T.G F w c ∧ V(F) ∩ T.Ω.bar ⊆ {w, c})
    (hdata : ∀ i, R.HasTwoSidedLongitude i U t z) : IsNearlyRural S ∨ HasSocietyObstruction S := by
  rcases R.windmill_or_fan_of_many_two_sided_longitudes hZ hTG hΩ hz ht hd hq hr hlink hdata with
    ⟨_, hm, _, _, _, _, _, hw⟩ | hf
  · exact nearlyRural_or_obstruction_of_windmill_in_linked_truncation hlift htr
      (fun j hj => hc j (by omega)) hw hm
  · obtain ⟨_, _, _, _, _, _, hf⟩ := hlift.lift_fan htr hf
    exact nearlyRural_or_obstruction_of_large_nested_fan hs hn hc hf

/-- Empty-interface caps with a common interior attachment classify a minimum
ordered linked truncation through an eighteen-vane windmill. -/
theorem OrderedMinimumBumpRegions.classification_of_empty_interfaces_in_minimum_linked_truncation
    {U : Society V E} {N : Neighborhood V E} {k r n d : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (htr : IsPlanarTruncation S U N)
    (hlink : HasOrderedTruncationLinkage S U) (hc : S.IsKConnected 6)
    (hmin : ∀ W I, IsPlanarTruncation U W I → HasOrderedTruncationLinkage U W →
      V(U.G).ncard ≤ V(W.G).ncard)
    {Z : Set V} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (hZ : Z ⊆ V(U.G)) (hTG : T.G = deleteVertices U.G Z) (hΩ : U.Ω.IsRestriction Zᶜ T.Ω)
    (hnc : ¬ ∃ P Q, T.IsCross P Q) (ht : U.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hzΩ : z ∉ U.Ω.bar) (hz : ∀ i, z ∈ regionInteriorAttachments U (R.left i) (R.right i) Z)
    (ha : ∀ i, regionInteriorAttachments U (R.left i) (R.right i) Z ⊆ {z})
    (hi : ∀ i, V(R.left i) ∩ V(R.right i) = ∅)
    (hr : (34 * d + 1) + Z.ncard + 1 ≤ r) : IsNearlyRural S ∨ HasSocietyObstruction S := by
  rcases R.strict_truncation_or_windmill_of_empty_interfaces (htr.connected hc) hZ hTG hΩ hnc
    ht hd hzΩ hz ha hi hr with ⟨W, I, ht', hl', hlt⟩ | ⟨_, _, _, _, _, hw⟩
  · exact (not_lt_of_ge (hmin W I ht' hl') hlt).elim
  · exact nearlyRural_or_obstruction_of_windmill_in_linked_truncation hlink htr
      (fun j hj => hc j (by omega)) hw le_rfl

/-- Select a sufficiently large family with no attachments or with the
same sole attachment. -/
theorem OrderedMinimumBumpRegions.select_by_sole_attachment
    {k r q : ℕ} (R : OrderedMinimumBumpRegions T k r) {Z : Set V}
    (hZ : Z ⊆ V(S.G))
    (ha : ∀ i, (regionInteriorAttachments S (R.left i) (R.right i) Z).ncard ≤ 1)
    (hr : (Z.ncard + 1) * (q - 1) < r) :
    (∃ e : Fin q ↪o Fin r, ∀ i, regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z = ∅) ∨
    ∃ (e : Fin q ↪o Fin r) (z : V), ∀ i,
      z ∈ regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z ∧
      regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z ⊆ {z} := by
  classical
  let A (i : Fin r) := regionInteriorAttachments S (R.left i) (R.right i) Z
  let f (i : Fin r) : Option V := if h : (A i).Nonempty then some h.choose else none
  let fin := S.finite_V.subset hZ
  let D := insert none (fin.toFinset.image some)
  have hfD (i : Fin r) (_ : i ∈ (Finset.univ : Finset (Fin r))) : f i ∈ D := by
    by_cases h : (A i).Nonempty
    · rw [show f i = some h.choose from dite_eq_left h]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨_, fin.mem_toFinset.mpr h.choose_spec.1, rfl⟩)
    · rw [show f i = none from dite_eq_right h]
      exact Finset.mem_insert_self _ _
  have hD : D.card ≤ Z.ncard + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Finset.card_image_of_injective _ (Option.some_injective V), ← ncard_coe_finset, Finite.coe_toFinset]
  have hr' : D.card * (q - 1) < (Finset.univ : Finset (Fin r)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hD).trans_lt hr
  obtain ⟨b, _, hb⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hfD hr'
  let J := Finset.univ.filter fun i => f i = b
  have hJ : q ≤ J.card := by change q - 1 < J.card at hb; omega
  let e := J.orderEmbOfCardLe hJ
  have he (i : Fin q) : f (e i) = b := (Finset.mem_filter.mp (J.orderEmbOfCardLe_mem hJ i)).2
  cases b with
  | none =>
    refine Or.inl ⟨e, fun i => not_nonempty_iff_eq_empty.mp fun h => ?_⟩
    have hf := he i
    rw [show f (e i) = some h.choose from dite_eq_left h] at hf
    cases hf
  | some z =>
    have hz (i : Fin q) : z ∈ A (e i) := by
      by_cases h : (A (e i)).Nonempty
      · have hf := he i
        rw [show f (e i) = some h.choose from dite_eq_left h] at hf
        exact (Option.some.inj hf) ▸ h.choose_spec
      · have hf := he i
        rw [show f (e i) = none from dite_eq_right h] at hf
        cases hf
    exact Or.inr ⟨e, z, fun i => ⟨hz i, fun v hv =>
      (ncard_le_one_iff (fin.subset (fun _ h => h.1))).mp (ha (e i)) hv (hz i)⟩⟩

/-- A sufficiently large poor family with empty interfaces classifies a
vertex-edge minimum linked truncation, for either placement of the attachment. -/
theorem OrderedMinimumBumpRegions.classification_of_poor_empty_interfaces
    {U : Society V E} {N : Neighborhood V E} {k r n d : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (htr : IsPlanarTruncation S U N)
    (hlink : HasOrderedTruncationLinkage S U) (hc : S.IsKConnected 6)
    (hmin : ∀ W I, IsPlanarTruncation U W I → HasOrderedTruncationLinkage U W →
      V(U.G).ncard ≤ V(W.G).ncard ∧ (V(U.G).ncard = V(W.G).ncard → E(U.G).ncard ≤ E(W.G).ncard))
    {Z : Set V} {t : Fin n → V} {X : Fin n → Graph V E}
    (hZ : Z ⊆ V(U.G)) (hTG : T.G = deleteVertices U.G Z) (hΩ : U.Ω.IsRestriction Zᶜ T.Ω)
    (hnc : ¬ ∃ P Q, T.IsCross P Q) (ht : U.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (ha : ∀ i, (regionInteriorAttachments U (R.left i) (R.right i) Z).ncard ≤ 1)
    (hi : ∀ i, V(R.left i) ∩ V(R.right i) = ∅)
    (hr : (Z.ncard + 1) * (34 * d + Z.ncard + 1) < r) :
    IsNearlyRural S ∨ HasSocietyObstruction S := by
  let q := 34 * d + Z.ncard + 2
  have hrq : (34 * d + 1) + Z.ncard + 1 ≤ q := by dsimp [q]; omega
  rcases R.select_by_sole_attachment (q := q) hZ ha (by simpa [q, Nat.add_assoc] using hr) with
    ⟨e, hnone⟩ | ⟨e, z, hattach⟩
  · have hclean (i : Fin q) : Disjoint (V(R.left (e i)) ∩ V(R.right (e i))) U.Ω.bar := by
      simp only [hi, empty_disjoint]
    obtain ⟨W, I, ht', hl', hlt⟩ :=
      (R.select e).strict_truncation_of_unattached_clean_interfaces (htr.connected hc) hZ hTG hΩ hnc
        ht.clockwise_t ht.range_t hnone hclean (by dsimp [q]; omega)
    exact (not_lt_of_ge (hmin W I ht' hl').1 hlt).elim
  · by_cases hzΩ : z ∈ U.Ω.bar
    · obtain ⟨a, c, b, P, Q, hw⟩ :=
        (R.select e).windmill_of_boundary_attachment_empty_interfaces (htr.connected hc) hmin hZ hTG hΩ hnc
          ht hd hzΩ (fun i => (hattach i).1) (fun i => (hattach i).2) (fun i => hi (e i)) hrq
      exact nearlyRural_or_obstruction_of_windmill_in_linked_truncation hlink htr
        (fun j hj => hc j (by omega)) hw le_rfl
    · exact (R.select e).classification_of_empty_interfaces_in_minimum_linked_truncation htr hlink hc
        (fun W I ht hl => (hmin W I ht hl).1) hZ hTG hΩ hnc ht hd hzΩ
        (fun i => (hattach i).1) (fun i => (hattach i).2) (fun i => hi (e i)) hrq

/-- A large ordered family of the poor rural regions either contains many
regions without an attachment or without an interface, or gives a common
hub with simultaneous spokes and exiting bumps. The two feet chosen in
each source region retain the order of the original boundary blocks. -/
theorem OrderedMinimumBumpRegions.poor_regions_or_exiting_bumps_and_spokes {d r n m : ℕ}
    (R : OrderedMinimumBumpRegions T (4 * d) r) {Z : Set V}
    (hZ : Z ⊆ V(S.G)) (hZcard : Z.ncard ≤ 8 * d)
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hm : (m - 1) * (8 * d + 1) < n)
    (hpoor : ∃ e : Fin n ↪o Fin r, ∀ i,
      (regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z).ncard ≤ 1 ∧
      ∃ A : Society V E, A.G = R.left (e i) ∧
        A.Ω.bar = V(R.left (e i)) ∩ (V(R.right (e i)) ∪ T.Ω.bar) ∧ A.IsRuralSociety) :
    ∃ e : Fin m ↪o Fin r,
      (∀ i, (regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z = ∅ ∨
          V(R.left (e i)) ∩ V(R.right (e i)) = ∅) ∧
        ∃ A : Society V E, A.G = R.left (e i) ∧
          A.Ω.bar = V(R.left (e i)) ∩ (V(R.right (e i)) ∪ T.Ω.bar) ∧ A.IsRuralSociety) ∨
      ∃ z ∈ Z, ∃ (a b c : Fin m → V) (P Q : Fin m → Graph V E),
        (∀ i, a i ∈ R.roots (e i) ∧ b i ∉ R.roots (e i) ∧ c i ∈ R.roots (e i) ∧
          IsBump S (P i) (a i) (b i) ∧ P i ≤ T.G ∧ IsGraphPathWithEnds S.G (Q i) z (c i) ∧
          V(Q i) ∩ S.Ω.bar ⊆ {z, c i} ∧
          V(Q i) \ {z} ⊆ V(R.left (e i)) \ V(R.right (e i))) ∧
        (∀ f : Fin m → V, (∀ i, f i = a i ∨ f i = c i) → S.Ω.IsClockwiseSeq (List.ofFn f)) ∧
        (∀ i j, Disjoint V(P i) V(Q j)) ∧
        (Pairwise fun i j => Disjoint (V(Q i) \ {z}) (V(Q j) \ {z})) := by
  classical
  obtain ⟨e, he⟩ := hpoor
  let A (i : Fin n) := regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z
  let K (i : Fin n) := V(R.left (e i)) ∩ V(R.right (e i))
  let key (i : Fin n) : Option V :=
    if h : (A i).Nonempty ∧ (K i).Nonempty then some h.1.choose else none
  let hfin := S.finite_V.subset hZ
  let keys := insert none (hfin.toFinset.image some)
  have hkeys (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) : key i ∈ keys := by
    unfold key
    split
    · rename_i h
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨_, hfin.mem_toFinset.mpr h.1.choose_spec.1, rfl⟩)
    · exact Finset.mem_insert_self _ _
  have hc : keys.card ≤ 8 * d + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Finset.card_image_of_injective _ (Option.some_injective V), ← ncard_coe_finset, Finite.coe_toFinset]
    exact Nat.add_le_add_right hZcard 1
  have hcount : keys.card * (m - 1) < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hc).trans_lt (by simpa only [mul_comm] using hm)
  obtain ⟨p, hp, hpcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hkeys hcount
  let I := (Finset.univ : Finset (Fin n)).filter fun i => key i = p
  have hmI : m ≤ I.card := by change m - 1 < I.card at hpcard; omega
  let f := I.orderEmbOfCardLe hmI
  have hf (i : Fin m) : key (f i) = p :=
    (Finset.mem_filter.mp (I.orderEmbOfCardLe_mem hmI i)).2
  refine ⟨f.trans e, ?_⟩
  cases p with
  | none =>
    left
    intro i
    have hnone : ¬ ((A (f i)).Nonempty ∧ (K (f i)).Nonempty) := by
      intro h
      have hh := hf i
      rw [show key (f i) = some h.1.choose from dite_eq_left h] at hh
      cases hh
    refine ⟨?_, (he (f i)).2⟩
    exact (eq_empty_or_nonempty (A (f i))).elim Or.inl (fun ha =>
      Or.inr ((eq_empty_or_nonempty (K (f i))).resolve_right fun hk => hnone ⟨ha, hk⟩))
  | some z =>
    right
    have hz : z ∈ Z := by
      rcases Finset.mem_insert.mp hp with h | h
      · cases h
      · obtain ⟨w, hw, h⟩ := Finset.mem_image.mp h
        exact Option.some.inj h ▸ hfin.mem_toFinset.mp hw
    have hdata (i : Fin m) : z ∈ A (f i) ∧ (K (f i)).Nonempty := by
      have h : (A (f i)).Nonempty ∧ (K (f i)).Nonempty := by
        by_contra hn
        have hh := hf i
        rw [show key (f i) = none from dite_eq_right hn] at hh
        cases hh
      have hh := hf i
      rw [show key (f i) = some h.1.choose from dite_eq_left h] at hh
      exact ⟨Option.some.inj hh ▸ h.1.choose_spec, h.2⟩
    let J := range (e ∘ f)
    have hmem (i : Fin m) : e (f i) ∈ J := mem_range_self i
    obtain ⟨a, b, c, P, Q, hloc, hdis, hd⟩ := R.exiting_bumps_and_spokes hTG hΩ hz J
      (by rintro _ ⟨i, rfl⟩; exact (hdata i).1)
      (by rintro _ ⟨i, rfl⟩; exact (hdata i).2)
    refine ⟨z, hz, a ∘ e ∘ f, b ∘ e ∘ f, c ∘ e ∘ f, P ∘ e ∘ f, Q ∘ e ∘ f,
      fun i => hloc _ (hmem i), ?_, fun i j => hdis _ (hmem i) _ (hmem j), ?_⟩
    · intro g hg
      apply (hΩ.isClockwiseSeq_iff.mp (R.clockwise_selected_roots (f.trans e) g ?_)).2
      intro i
      rcases hg i with hi | hi
      · exact hi.symm ▸ (hloc _ (hmem i)).1
      · exact hi.symm ▸ (hloc _ (hmem i)).2.2.1
    · intro i j hij
      exact hd (hmem i) (hmem j) ((e.injective.comp f.injective).ne hij)

section

variable {C : Society V E}

/-- If the interface has at most one gate before the old roots and at most
one after them, a cross through the attachment has its spoke foot among
the old roots. The bump's ends may still be interface vertices. -/
theorem rural_or_local_spoke_of_extreme_interface
    {z : V} {K₁ L K₂ : List V} (hK₁ : K₁.length ≤ 1) (hK₂ : K₂.length ≤ 1)
    (horder : C.Ω.IsClockwiseSeq (z :: (K₁ ++ L ++ K₂)))
    (hbar : {v | v ∈ z :: (K₁ ++ L ++ K₂)} = C.Ω.bar)
    (hc : C.IsKConnected 4) (hnc : ¬ ∃ P Q, (C.deleteBarVertex z).IsCross P Q) :
    C.IsRuralSociety ∨ ∃ (a b : Fin (K₁ ++ L ++ K₂).length) (c : Fin L.length) (P Q : Graph V E),
      a.val < K₁.length + c.val ∧ K₁.length + c.val < b.val ∧
      IsBump C P ((K₁ ++ L ++ K₂).get a) ((K₁ ++ L ++ K₂).get b) ∧
      IsGraphPathWithEnds C.G Q z (L.get c) ∧
      V(Q) ∩ C.Ω.bar ⊆ {z, L.get c} ∧ Disjoint V(P) V(Q) := by
  by_cases hcross : ∃ P Q, C.IsCross P Q
  · right
    let H := K₁ ++ L ++ K₂
    let t : Fin (H.length + 1) → V := Fin.cons z H.get
    have ht : List.ofFn t = z :: H := by
      rw [List.ofFn_succ]
      exact congrArg (z :: ·) (List.ofFn_get H)
    have hrange : range t = C.Ω.bar := by
      rw [← hbar, ← ht]
      ext v
      exact List.mem_ofFn.symm
    obtain ⟨a, c, b, P, Q, hac, hcb, hp, hq, hQbar, hd⟩ :=
      bracketed_spoke_of_cross_at_boundary_cut (ht.symm ▸ horder) hrange hnc hcross
    have hzP : z ∉ V(P) := fun hz => Set.disjoint_left.mp hd hz hq.left_mem
    have ha : a ≠ 0 := fun he => hzP (show t 0 ∈ V(P) from he ▸ hp.1.1.left_mem)
    have hc' : c ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt hac)
    have hb : b ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt hcb)
    let ia := a.pred ha
    let ic := c.pred hc'
    let ib := b.pred hb
    have hsa : ia.succ = a := Fin.succ_pred _ _
    have hsc : ic.succ = c := Fin.succ_pred _ _
    have hsb : ib.succ = b := Fin.succ_pred _ _
    have hac' : ia < ic := Fin.succ_lt_succ_iff.mp (hsa.symm ▸ hsc.symm ▸ hac)
    have hcb' : ic < ib := Fin.succ_lt_succ_iff.mp (hsc.symm ▸ hsb.symm ▸ hcb)
    have hbound : ib.val < K₁.length + L.length + K₂.length := by
      have h := ib.isLt
      simpa only [H, List.length_append] using h
    have hlo : K₁.length ≤ ic.val := by omega
    have hhi : ic.val < K₁.length + L.length := by omega
    let j : Fin L.length := ⟨ic.val - K₁.length, by omega⟩
    have hj : K₁.length + j.val = ic.val := by dsimp [j]; omega
    have hva : t a = H.get ia := by rw [← hsa]; rfl
    have hvb : t b = H.get ib := by rw [← hsb]; rfl
    have hvc : t c = L.get j := by
      rw [← hsc]
      change H[ic.val] = L[j.val]
      rw [List.getElem_append_left (show ic.val < (K₁ ++ L).length from by simpa only [List.length_append] using hhi)]
      rw [List.getElem_append_right hlo]
    rw [hva, hvb] at hp
    rw [hvc] at hq hQbar
    exact ⟨ia, ib, j, P, Q, hj.symm ▸ hac', hj.symm ▸ hcb', hp, hq, hQbar, hd⟩
  · exact Or.inl (rural_of_no_cross hc hcross)

private theorem extend_linked_clean_bump {U : Society V E} (hCU : C.G ≤ U.G)
    (hbar : V(C.G) ∩ U.Ω.bar ⊆ C.Ω.bar)
    {f : V → V} {R : V → Graph V E}
    (hR : ∀ v ∈ C.Ω.bar, f v ∈ U.Ω.bar ∧ IsGraphPathWithEnds U.G (R v) v (f v) ∧
      V(R v) ∩ V(C.G) = {v} ∧ V(R v) ∩ U.Ω.bar = {f v})
    (hRd : C.Ω.bar.Pairwise fun x y => Disjoint V(R x) V(R y))
    {P : Graph V E} {a b : V} (hp : IsBump C P a b) :
    ∃ P', IsBump U P' (f a) (f b) ∧ V(P') = V(R a) ∪ V(P) ∪ V(R b) := by
  have ha := hp.1.2.2.1
  have hb := hp.1.2.2.2
  have hpG := hp.1.1.le.trans hCU
  have meet {v : V} (hv : v ∈ C.Ω.bar) (hvP : v ∈ V(P)) : V(R v) ∩ V(P) = {v} := by
    exact (show V(R v) ∩ V(P) ⊆ {v} from
      fun _ hw => (hR v hv).2.2.1 ▸ ⟨hw.1, hp.1.1.le.vertexSet_mono hw.2⟩).antisymm
      (singleton_subset_iff.mpr ⟨(hR v hv).2.1.left_mem, hvP⟩)
  let B := subgraphUnion U.G (R a) P
  have hB : IsGraphPathWithEnds U.G B (f a) b :=
    (hR a ha).2.1.symm.subgraphUnion (hp.1.1.mono hCU) (meet ha hp.1.1.left_mem)
  have hBV : V(B) = V(R a) ∪ V(P) := vertexSet_subgraphUnion _ _ _
  have hmeet : V(B) ∩ V(R b) = {b} := by
    rw [hBV, union_inter_distrib_right, (hRd ha hb hp.1.2.1).inter_eq, empty_union, inter_comm]
    exact meet hb hp.1.1.right_mem
  let P' := subgraphUnion U.G B (R b)
  have hP' := hB.subgraphUnion (hR b hb).2.1 hmeet
  have hPV : V(P') = V(R a) ∪ V(P) ∪ V(R b) := by
    rw [show V(P') = V(B) ∪ V(R b) from vertexSet_subgraphUnion _ _ _, hBV]
  refine ⟨P', ⟨⟨hP', ?_, (hR a ha).1, (hR b hb).1⟩, ?_⟩, hPV⟩
  · intro he
    exact Set.disjoint_left.mp (hRd ha hb hp.1.2.1) (hR a ha).2.1.right_mem
      (he.symm ▸ (hR b hb).2.1.right_mem)
  · have fixed {v : V} (hv : v ∈ C.Ω.bar) (hvU : v ∈ U.Ω.bar) : v = f v :=
      mem_singleton_iff.mp ((hR v hv).2.2.2 ▸ ⟨(hR v hv).2.1.left_mem, hvU⟩)
    rw [hPV]
    rintro v ⟨(hv | hv) | hv, hvU⟩
    · exact Or.inl (mem_singleton_iff.mp ((hR a ha).2.2.2 ▸ ⟨hv, hvU⟩))
    · rcases hp.2 ⟨hv, hbar ⟨hp.1.1.le.vertexSet_mono hv, hvU⟩⟩ with he | he
      · exact Or.inl (he.trans (fixed ha (he ▸ hvU)))
      · exact Or.inr (he.trans (fixed hb (he ▸ hvU)))
    · exact Or.inr (mem_singleton_iff.mp ((hR b hb).2.2.2 ▸ ⟨hv, hvU⟩))

private theorem projected_bracket_of_extreme_interface
    {U : Society V E} (hCU : C.G ≤ U.G) (hcommon : V(C.G) ∩ U.Ω.bar ⊆ C.Ω.bar)
    {f : V → V} {R : V → Graph V E}
    (hR : ∀ v ∈ C.Ω.bar, f v ∈ U.Ω.bar ∧ IsGraphPathWithEnds U.G (R v) v (f v) ∧
      V(R v) ∩ V(C.G) = {v} ∧ V(R v) ∩ U.Ω.bar = {f v})
    (hRd : C.Ω.bar.Pairwise fun x y => Disjoint V(R x) V(R y))
    (hOrd : ∀ K, (∀ v ∈ K, v ∈ C.Ω.bar) →
      (C.Ω.IsClockwiseSeq K ↔ U.Ω.IsClockwiseSeq (K.map f)))
    {z : V} {K₁ L K₂ : List V} (hK₁ : K₁.length ≤ 1) (hK₂ : K₂.length ≤ 1)
    (horder : C.Ω.IsClockwiseSeq (z :: (K₁ ++ L ++ K₂)))
    (hbar : {v | v ∈ z :: (K₁ ++ L ++ K₂)} = C.Ω.bar)
    (hzU : z ∈ U.Ω.bar) (hLU : ∀ v ∈ L, v ∈ U.Ω.bar)
    (hc : C.IsKConnected 4) (hnc : ¬ ∃ P Q, (C.deleteBarVertex z).IsCross P Q) :
    C.IsRuralSociety ∨ ∃ (a b : V) (c : Fin L.length) (P Q P' : Graph V E),
      a ∈ K₁ ++ L ∧ b ∈ L ++ K₂ ∧
      IsBump U P' (f a) (f b) ∧ V(P') = V(R a) ∪ V(P) ∪ V(R b) ∧ P ≤ C.G ∧
      IsGraphPathWithEnds C.G Q z (L.get c) ∧
      V(Q) ∩ C.Ω.bar ⊆ {z, L.get c} ∧ Disjoint V(P') V(Q) ∧
      U.Ω.IsClockwiseSeq [z, f a, L.get c, f b] := by
  rcases rural_or_local_spoke_of_extreme_interface hK₁ hK₂ horder hbar hc hnc with hr | h
  · exact Or.inl hr
  obtain ⟨i, j, c, P, Q, hic, hcj, hp, hq, hqb, hd⟩ := h
  right
  let H := K₁ ++ L ++ K₂
  let a := H.get i
  let b := H.get j
  have ha := hp.1.2.2.1
  have hb := hp.1.2.2.2
  have hzC : z ∈ C.Ω.bar := hbar ▸ (show z ∈ {v | v ∈ z :: H} from by simp)
  have hcC : L.get c ∈ C.Ω.bar := hbar ▸ (show L.get c ∈ {v | v ∈ z :: H} from by simp [H])
  have hfix (x : V) (hx : x ∈ C.Ω.bar) (hx' : x ∈ U.Ω.bar) : x = f x :=
    mem_singleton_iff.mp ((hR x hx).2.2.2 ▸ ⟨(hR x hx).2.1.left_mem, hx'⟩)
  have hcU := hLU (L.get c) (List.get_mem L c)
  have hci : K₁.length + c.val < H.length := by
    exact hcj.trans (show j.val < H.length from j.isLt)
  let c' : Fin H.length := ⟨K₁.length + c.val, hci⟩
  have hcf : H.get c' = L.get c := by
    change H[K₁.length + c.val] = L[c.val]
    rw [List.getElem_append_left (show K₁.length + c.val < (K₁ ++ L).length from by
      have h : K₁.length + c.val < K₁.length + L.length := Nat.add_lt_add_left c.isLt _
      simpa only [List.length_append] using h)]
    rw [List.getElem_append_right (by omega)]
    simp
  let t : Fin (H.length + 1) → V := Fin.cons z H.get
  have htf : List.ofFn t = z :: H := by
    rw [List.ofFn_succ]
    exact congrArg (z :: ·) (List.ofFn_get H)
  let e : Fin 4 → Fin (H.length + 1) := ![0, i.succ, c'.succ, j.succ]
  have he : StrictMono e := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp only [Fin.lt_def] at hpq ⊢ <;> simp [e, c'] <;> omega
  have hcw := clockwise_sublist_of_strictMono (htf.symm ▸ horder) he
  have hcl : C.Ω.IsClockwiseSeq [z, a, L.get c, b] := by
    have hel : t ∘ e = ![z, a, L.get c, b] := by
      funext k
      fin_cases k
      · rfl
      · rfl
      · exact hcf
      · rfl
    rw [hel] at hcw
    exact hcw
  have hclU : U.Ω.IsClockwiseSeq [z, f a, L.get c, f b] := by
    simpa only [List.map_cons, List.map_nil, ← hfix z hzC hzU, ← hfix _ hcC hcU] using
      (hOrd _ hcl.2.1).mp hcl
  obtain ⟨P', hp', hPV⟩ := extend_linked_clean_bump hCU hcommon hR hRd hp
  have hAd : Disjoint V(R a) V(Q) := by
    refine Set.disjoint_left.mpr fun v hv hr => ?_
    have he' : v = a := mem_singleton_iff.mp
      ((hR a ha).2.2.1 ▸ ⟨hv, hq.le.vertexSet_mono hr⟩)
    have hcontra : a ∈ V(Q) := he' ▸ hr
    exact Set.disjoint_left.mp hd hp.1.1.left_mem hcontra
  have hBd : Disjoint V(R b) V(Q) := by
    refine Set.disjoint_left.mpr fun v hv hr => ?_
    have he' : v = b := mem_singleton_iff.mp
      ((hR b hb).2.2.1 ▸ ⟨hv, hq.le.vertexSet_mono hr⟩)
    have hcontra : b ∈ V(Q) := he' ▸ hr
    exact Set.disjoint_left.mp hd hp.1.1.right_mem hcontra
  refine ⟨a, b, c, P, Q, P', ?_, ?_, hp', hPV, hp.1.1.le, hq, hqb, ?_, hclU⟩
  · change H[i.val] ∈ K₁ ++ L
    have hi : i.val < (K₁ ++ L).length := by
      have h : i.val < K₁.length + L.length := by have h := c.isLt; omega
      simpa only [List.length_append] using h
    rw [List.getElem_append_left hi]
    exact List.getElem_mem _
  · change H[j.val] ∈ L ++ K₂
    have hb' : K₁.length ≤ j.val := by omega
    by_cases hj : j.val < (K₁ ++ L).length
    · rw [List.getElem_append_left hj, List.getElem_append_right hb']
      exact List.mem_append_left _ (List.getElem_mem _)
    · rw [List.getElem_append_right (le_of_not_gt hj)]
      exact List.mem_append_right _ (List.getElem_mem _)
  · rw [hPV, disjoint_union_left, disjoint_union_left]
    exact ⟨⟨hAd, hd⟩, hBd⟩

/-- A one-gate cap with an interior attachment either descends or provides
a bracketed exit and a spoke contained in its own strict interior. -/
theorem OrderedMinimumBumpRegions.strict_truncation_or_bracketed_single_gate
    {k r : ℕ} (R : OrderedMinimumBumpRegions T k r) (i : Fin r)
    {U : Society V E} {Z : Set V} {z w : V}
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hz : z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (hzΩ : z ∉ S.Ω.bar) (ha : regionInteriorAttachments S (R.left i) (R.right i) Z ⊆ {z})
    (hw : V(R.left i) ∩ V(R.right i) = {w}) (hwΩ : w ∉ S.Ω.bar)
    (hUG : U.G = deleteVertices S.G (Z \ {z})) (hUΩ : U.Ω.bar = insert z T.Ω.bar)
    (hnc : ¬ ∃ P Q, (U.deleteBarVertex z).IsCross P Q)
    {F G L M : List V} (hUord : U.Ω.IsClockwiseSeq (z :: (F ++ L ++ G)))
    (hUbar : {v | v ∈ z :: (F ++ L ++ G)} = U.Ω.bar)
    (houter : S.Ω.IsClockwiseSeq (L ++ M))
    (houterBar : {v | v ∈ L ++ M} = S.Ω.bar) (hL : {v | v ∈ L} = R.roots i) :
    (∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧ V(W.G).ncard < V(S.G).ncard) ∨
    ∃ (a b c : V) (P Q : Graph V E), (a ∈ R.roots i ∨ b ∈ R.roots i) ∧ c ∈ R.roots i ∧
      IsBump T P a b ∧ IsGraphPathWithEnds S.G Q z c ∧
      V(Q) ∩ S.Ω.bar ⊆ {z, c} ∧ V(Q) \ {z} ⊆ V(R.left i) \ V(R.right i) ∧
      Disjoint V(P) V(Q) ∧ U.Ω.IsClockwiseSeq [z, a, c, b] := by
  classical
  obtain ⟨A, B, hAB, hAv, _, hI, _, hAΩ, hcA, hAU, hlink, hLeft, _, _, _⟩ :=
    R.exists_linked_single_attachment_cap_clean i hc hZ hz.1 hTG hΩ ha hUG hUΩ
  obtain ⟨f, H, hH, hHd, hOrder⟩ := hlink
  have hzU : z ∈ U.Ω.bar := hUΩ.symm ▸ mem_insert z _
  have hOld {v : V} (hv : v ∈ V(R.left i)) : v ∉ Z :=
    (hTG ▸ (R.separation i).1.vertexSet_mono hv : v ∈ V(deleteVertices S.G Z)).2
  have hwA : w ∈ V(R.left i) := (hw.symm ▸ mem_singleton w : w ∈ V(R.left i) ∩ V(R.right i)).1
  have hwT : w ∉ T.Ω.bar := fun h => hwΩ (hΩ.bar_subset h)
  have hwz : w ≠ z := fun e => hOld hwA (e.symm ▸ hz.1)
  have hfront : V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar) = insert w (R.roots i) := by
    ext v
    constructor
    · rintro ⟨hva, hvb | hvT⟩
      · exact Or.inl (mem_singleton_iff.mp (hw ▸ ⟨hva, hvb⟩))
      · by_cases h : v ∈ R.roots i
        · exact Or.inr h
        · have hvw : v = w := mem_singleton_iff.mp
            (hw ▸ (show v ∈ V(R.left i) ∩ V(R.right i) from ⟨hva, R.complement_right i ⟨hvT, h⟩⟩))
          exact (hwT (hvw ▸ hvT)).elim
    · rintro (rfl | hv)
      · exact ⟨hwA, Or.inl (hw.symm ▸ mem_singleton v : v ∈ V(R.left i) ∩ V(R.right i)).2⟩
      · exact ⟨R.roots_left i hv, Or.inr (R.roots_boundary i hv)⟩
  have hmarks : A.Ω.bar = insert z (insert w (R.roots i)) := hAΩ.trans (congrArg (insert z) hfront)
  have hzA : z ∈ A.Ω.bar := hmarks.symm ▸ mem_insert z _
  have hwA' : w ∈ A.Ω.bar := hmarks.symm ▸ mem_insert_of_mem _ (mem_insert w _)
  have hLA (v : V) (hv : v ∈ L) : v ∈ A.Ω.bar :=
    hmarks.symm ▸ mem_insert_of_mem _ (mem_insert_of_mem _ (hL ▸ hv))
  have hLU (v : V) (hv : v ∈ L) : v ∈ U.Ω.bar :=
    hUΩ.symm ▸ mem_insert_of_mem _ (R.roots_boundary i (hL ▸ hv))
  have hFix (v : V) (hv : v ∈ A.Ω.bar) (hu : v ∈ U.Ω.bar) : f v = v :=
    (mem_singleton_iff.mp ((hH v hv).2.2.2 ▸ ⟨(hH v hv).2.1.left_mem, hu⟩)).symm
  have hFz := hFix z hzA hzU
  have hFL : L.map f = L := by
    calc
      L.map f = L.map id := List.map_congr_left fun v hv => hFix v (hLA v hv) (hLU v hv)
      _ = L := List.map_id L
  have hfwz : f w ≠ z := fun e => Set.disjoint_left.mp (hHd hwA' hzA hwz)
    ((hH w hwA').2.1.right_mem) ((e.trans hFz.symm).symm ▸ (hH z hzA).2.1.right_mem)
  have hfwL : f w ∉ L := by
    intro hf
    have hNe : w ≠ f w := fun he => hwT (he.symm ▸ R.roots_boundary i (hL ▸ hf))
    exact Set.disjoint_left.mp (hHd hwA' (hLA _ hf) hNe) (hH w hwA').2.1.right_mem
      ((congrArg (fun v => v ∈ V(H (f w))) (hFix _ (hLA _ hf) (hLU _ hf))).mp
        ((hH (f w) (hLA _ hf)).2.1.right_mem))
  have hfw : f w ∈ F ∨ f w ∈ G := by
    rcases List.mem_cons.mp (hUbar.symm ▸ (hH w hwA').1) with e | h
    · exact (hfwz e).elim
    · rcases List.mem_append.mp h with hl | hr
      · exact Or.inl ((List.mem_append.mp hl).resolve_right hfwL)
      · exact Or.inr hr
  have hcommon : V(A.G) ∩ U.Ω.bar ⊆ A.Ω.bar := by
    intro v hv
    rcases mem_insert_iff.mp (hAv ▸ hv.1) with e | h
    · exact e.symm ▸ hzA
    rcases mem_insert_iff.mp (hUΩ ▸ hv.2) with e | h'
    · exact e.symm ▸ hzA
    exact hAΩ.symm ▸ mem_insert_of_mem _ ⟨h, Or.inr h'⟩
  have hncA : ¬ ∃ P Q, (A.deleteBarVertex z).IsCross P Q := by
    rintro ⟨P, Q, hpq⟩
    obtain ⟨⟨dp, a, b, c, d, hp, hq, hcross⟩, hzavoid⟩ := isCross_deleteBarVertex_iff.mp hpq
    obtain ⟨P₀, hPP, Q₀, hQQ, a₀, b₀, c₀, d₀, hp₀, hq₀, hd, ho⟩ :=
      ExtLinkages.exists_clean_cross_subpaths hp hq dp hcross
    obtain ⟨P', hp', hPV⟩ := extend_linked_clean_bump hAU hcommon hH hHd
      (show IsBump A P₀ a₀ b₀ from ⟨hp₀.1, hp₀.2.subset⟩)
    obtain ⟨Q', hq', hQV⟩ := extend_linked_clean_bump hAU hcommon hH hHd
      (show IsBump A Q₀ c₀ d₀ from ⟨hq₀.1, hq₀.2.subset⟩)
    have noZ {v : V} (hv : v ∈ A.Ω.bar) (hne : v ≠ z) : z ∉ V(H v) := by
      intro hp
      exact hne (mem_singleton_iff.mp ((hH v hv).2.2.1 ▸ ⟨hp, A.bar_subset hzA⟩)).symm
    have arm {v : V} {E : Graph V E} (hv : v ∈ A.Ω.bar) (hE : E ≤ A.G) (h : v ∉ V(E)) :
        Disjoint V(H v) V(E) := Set.disjoint_left.mpr fun _ hp hq =>
      h (mem_singleton_iff.mp ((hH v hv).2.2.1 ▸
        (show _ ∈ V(H v) ∩ V(A.G) from ⟨hp, hE.vertexSet_mono hq⟩)) ▸ hq)
    have ap := hp₀.1.2.2.1
    have bp := hp₀.1.2.2.2
    have cq := hq₀.1.2.2.1
    have dq := hq₀.1.2.2.2
    have al := hp₀.1.1.left_mem
    have ar := hp₀.1.1.right_mem
    have cl := hq₀.1.1.left_mem
    have cr := hq₀.1.1.right_mem
    have hm {u v : V} (hu : u ∈ V(P₀)) (hv : v ∈ V(Q₀)) : u ≠ v :=
      fun e => Set.disjoint_left.mp hd hu (e.symm ▸ hv)
    have hPPP {v : V} (hv : v ∈ V(P₀)) : v ≠ z :=
      fun e => hzavoid (Or.inl (e ▸ hPP.vertexSet_mono hv))
    have hQQQ {v : V} (hv : v ∈ V(Q₀)) : v ≠ z :=
      fun e => hzavoid (Or.inr (e ▸ hQQ.vertexSet_mono hv))
    have hzBoth : z ∉ V(P') ∪ V(Q') := by
      rw [hPV, hQV]
      rintro (((h | h) | h) | ((h | h) | h))
      · exact noZ ap (hPPP al) h
      · exact hPPP h rfl
      · exact noZ bp (hPPP ar) h
      · exact noZ cq (hQQQ cl) h
      · exact hQQQ h rfl
      · exact noZ dq (hQQQ cr) h
    have hDis : Disjoint V(P') V(Q') := by
      rw [hPV, hQV, disjoint_union_left, disjoint_union_left]
      simp only [disjoint_union_right]
      exact ⟨⟨⟨⟨hHd ap cq (hm al cl), arm ap hq₀.1.1.le (Set.disjoint_left.mp hd al)⟩,
        hHd ap dq (hm al cr)⟩,
        ⟨⟨(arm cq hp₀.1.1.le (Set.disjoint_left.mp hd.symm cl)).symm, hd⟩,
          (arm dq hp₀.1.1.le (Set.disjoint_left.mp hd.symm cr)).symm⟩⟩,
        ⟨⟨hHd bp cq (hm ar cl), arm bp hq₀.1.1.le (Set.disjoint_left.mp hd ar)⟩, hHd bp dq (hm ar cr)⟩⟩
    have hor : U.Ω.Crosses (f a₀) (f b₀) (f c₀) (f d₀) := ho.elim
      (fun h => Or.inl ((hOrder _ h.2.1).mp h)) (fun h => Or.inr ((hOrder _ h.2.1).mp h))
    exact hnc ⟨P', Q', isCross_deleteBarVertex_iff.mpr
      ⟨⟨hDis, _, _, _, _, hp'.1, hq'.1, hor⟩, hzBoth⟩⟩
  let goal := (∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧ V(W.G).ncard < V(S.G).ncard) ∨
    ∃ (a b c : V) (P Q : Graph V E), (a ∈ R.roots i ∨ b ∈ R.roots i) ∧ c ∈ R.roots i ∧
      IsBump T P a b ∧ IsGraphPathWithEnds S.G Q z c ∧
      V(Q) ∩ S.Ω.bar ⊆ {z, c} ∧ V(Q) \ {z} ⊆ V(R.left i) \ V(R.right i) ∧
      Disjoint V(P) V(Q) ∧ U.Ω.IsClockwiseSeq [z, a, c, b]
  have go (K₁ K₂ K : List V) (hK₁ : K₁.length ≤ 1) (hK₂ : K₂.length ≤ 1)
      (hK : K₁ ++ K₂ = [w]) (hAord : A.Ω.IsClockwiseSeq (z :: (K₁ ++ L ++ K₂)))
      (hAb : {v | v ∈ z :: (K₁ ++ L ++ K₂)} = A.Ω.bar)
      (hcap : A.Ω.IsClockwiseSeq (L ++ K.reverse))
      (hcapBar : {v | v ∈ L ++ K.reverse} = A.Ω.bar)
      (hKI : {v | v ∈ K} = V(A.G) ∩ V(B)) : goal := by
    rcases projected_bracket_of_extreme_interface hAU hcommon hH hHd hOrder
      hK₁ hK₂ hAord hAb hzU hLU (fun j hj => hcA j (by omega)) hncA with hr | h
    · left
      obtain ⟨a, Q, P, ha', hQ, hQΩ, hQV, hP, hPP⟩ := R.spoke_and_interface_linkage i hTG hΩ hz
      exact R.strict_truncation_of_rural_augmented_interface i hTG hΩ hz.1 hAB hAv hLeft hI
        (by
          rw [hI, hw]
          exact Set.disjoint_left.mpr fun v hv hvΩ =>
            (mem_insert_iff.mp hv).elim (fun he => hzΩ (he ▸ hvΩ))
              (fun he => hwΩ ((mem_singleton_iff.mp he) ▸ hvΩ)))
        ha' hQ hQΩ hQV hP hPP houter houterBar hL hKI hcap hcapBar hr
    · right
      obtain ⟨a, b, c, P, Q, P', ha', hb', hp', _, _, hq, hqb, hd, hfin⟩ := h
      have hl : a ∈ L ∨ b ∈ L := by
        by_contra! h
        have haK := (List.mem_append.mp ha').resolve_right h.1
        have hbK := (List.mem_append.mp hb').resolve_left h.2
        have haw : a = w := by simpa only [hK, List.mem_cons, List.not_mem_nil, or_false] using (List.mem_append_left K₂ haK)
        have hbw : b = w := by simpa only [hK, List.mem_cons, List.not_mem_nil, or_false] using (List.mem_append_right K₁ hbK)
        exact hp'.1.2.1 (congrArg f (haw.trans hbw.symm))
      have hca : L.get c ∈ R.roots i := hL ▸ (show L.get c ∈ {v | v ∈ L} from List.get_mem L c)
      have hcz : L.get c ≠ z := fun e => hzΩ (e ▸ hΩ.bar_subset (R.roots_boundary i hca))
      have hqw : w ∉ V(Q) := fun hwQ =>
        (hqb ⟨hwQ, hwA'⟩).elim hwz (fun e => hwΩ (e.symm ▸ hΩ.bar_subset (R.roots_boundary i hca)))
      have hqs : V(Q) \ {z} ⊆ V(R.left i) \ V(R.right i) := by
        intro v hv
        have hvA := (mem_insert_iff.mp (hAv ▸ hq.le.vertexSet_mono hv.1)).resolve_left hv.2
        exact ⟨hvA, fun hvB => hqw ((mem_singleton_iff.mp
          (hw ▸ (show v ∈ V(R.left i) ∩ V(R.right i) from ⟨hvA, hvB⟩))) ▸ hv.1)⟩
      have hpT : P' ≤ T.G := by
        have hPz : z ∉ V(P') := fun h => Set.disjoint_left.mp hd h hq.left_mem
        have hPU := hp'.1.1.le
        refine ⟨fun v hv => ?_, ?_⟩
        · have h : v ∈ V(deleteVertices S.G (Z \ {z})) := hUG ▸ hPU.vertexSet_mono hv
          exact hTG.symm ▸ ⟨h.1, fun hvZ => h.2 ⟨hvZ, fun he => hPz (he ▸ hv)⟩⟩
        · intro e u v h
          have hu := (show v ∈ V(deleteVertices S.G (Z \ {z})) from hUG ▸ hPU.vertexSet_mono h.right_mem).2
          have hv := (show u ∈ V(deleteVertices S.G (Z \ {z})) from hUG ▸ hPU.vertexSet_mono h.left_mem).2
          exact hTG.symm ▸ (deleteVertices_isLink _ _).mpr
            ⟨(deleteVertices_isLink _ _).mp (hUG ▸ (h.mono hPU)) |>.1,
              fun hZ' => hv ⟨hZ', fun e => hPz (e ▸ h.left_mem)⟩,
              fun hZ' => hu ⟨hZ', fun e => hPz (e ▸ h.right_mem)⟩⟩
      have hbnd : T.Ω.bar ⊆ U.Ω.bar := hUΩ.symm ▸ subset_insert z T.Ω.bar
      have haT : f a ∈ T.Ω.bar := (mem_insert_iff.mp (hUΩ ▸ hp'.1.2.2.1)).resolve_left
        (fun e => (List.nodup_cons.mp hfin.1).1 (by simp [e]))
      have hbT : f b ∈ T.Ω.bar := (mem_insert_iff.mp (hUΩ ▸ hp'.1.2.2.2)).resolve_left
        (fun e => (List.nodup_cons.mp hfin.1).1 (by simp [e]))
      have hroot {v : V} (hv : v ∈ L) : f v ∈ R.roots i := by
        rw [hFix v (hLA _ hv) (hLU _ hv)]
        exact hL ▸ hv
      exact ⟨f a, f b, L.get c, P', Q, hl.imp (fun h => hroot h) (fun h => hroot h), hca,
        ⟨⟨hp'.1.1.of_le hpT, hp'.1.2.1, haT, hbT⟩, fun v hv => hp'.2 ⟨hv.1, hbnd hv.2⟩⟩,
        hq.mono hAB.1, fun v hv => hqb ⟨hv.1, hcommon ⟨hq.le.vertexSet_mono hv.1,
          hUΩ.symm ▸ mem_insert_of_mem _ (hΩ.1.symm ▸ ⟨hv.2, hOld (hqs ⟨hv.1, fun e => hzΩ (e ▸ hv.2)⟩).1⟩)⟩⟩,
        hqs, hd, hfin⟩
  -- The gate's image lies on one of the two complementary intervals.
  rcases hfw with hLeftw | hRightw
  · have hu : U.Ω.IsClockwiseSeq (z :: f w :: L) := hUord.sublist (List.Sublist.cons_cons _ (by
      simpa using ((List.singleton_sublist.mpr hLeftw).append (List.Sublist.refl L)).append (List.nil_sublist G)))
    have haord : A.Ω.IsClockwiseSeq (z :: w :: L) := (hOrder _ (fun _ h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact hzA
      · rcases List.mem_cons.mp h with rfl | h
        · exact hwA'
        · exact hLA _ h)).mpr (by simpa [hFz, hFL] using hu)
    refine go [w] [] [w, z] (by simp) (by simp) (by simp) (by simpa using haord)
      (by ext v; rw [hmarks, ← hL]; simp) ?_ ?_ ?_
    · simpa using (show A.Ω.IsClockwiseSeq ([z, w] ++ L) from haord).append_comm
    · ext v; rw [hmarks, ← hL]; simp [or_assoc, or_comm]
    · ext v; rw [hI, hw]; simp [or_comm]
  · have hu : U.Ω.IsClockwiseSeq (z :: (L ++ [f w])) := hUord.sublist (List.Sublist.cons_cons _ (by
      simpa [List.append_assoc] using
        ((List.nil_sublist F).append ((List.Sublist.refl L).append (List.singleton_sublist.mpr hRightw)))))
    have haord : A.Ω.IsClockwiseSeq (z :: (L ++ [w])) := (hOrder _ (fun _ h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact hzA
      · rcases List.mem_append.mp h with h | h
        · exact hLA _ h
        · have he := List.mem_singleton.mp h
          exact he.symm ▸ hwA')).mpr (by simpa [hFz, hFL] using hu)
    refine go [] [w] [z, w] (by simp) (by simp) (by simp) (by simpa using haord)
      (by ext v; rw [hmarks]; simp [← hL, or_comm]) ?_ ?_ ?_
    · simpa [List.append_assoc] using (show A.Ω.IsClockwiseSeq ([z] ++ (L ++ [w])) from haord).append_comm
    · ext v; rw [hmarks, ← hL]; simp [or_assoc, or_comm]
    · ext v; rw [hI, hw]; simp [or_comm]

private theorem disjoint_strict_side_of_single_gate {G A B P : Graph V E} {a b w : V}
    (hs : IsGraphSeparation G A B) (hK : V(A) ∩ V(B) = {w})
    (hp : IsGraphPathWithEnds G P a b) (ha : a ∉ V(A) \ V(B)) (hb : b ∉ V(A) \ V(B)) :
    Disjoint V(P) (V(A) \ V(B)) := by
  refine Set.disjoint_left.mpr fun v hv hvs => ?_
  have hEnd {x : V} (hx : x ∈ V(G)) (h : x ∉ V(A) \ V(B)) : x ∈ V(B) := by
    exact (show x ∈ V(A) ∪ V(B) from hs.2.2.1.symm ▸ hx).elim
      (fun hx => by_contra fun ne => h ⟨hx, ne⟩) id
  obtain ⟨P₁, P₂, _, _, h₁, h₂, _, hPsplit, _⟩ := hp.exists_split_at hv
  obtain ⟨u, hu, huK⟩ := exists_mem_inter_of_isGraphPathWithEnds (IsGraphSeparation.symm hs)
    (h₁.mono hp.le) (hEnd (hp.le.vertexSet_mono hp.left_mem) ha) hvs.1
  obtain ⟨x, hx, hxK⟩ := exists_mem_inter_of_isGraphPathWithEnds hs
    (h₂.mono hp.le) hvs.1 (hEnd (hp.le.vertexSet_mono hp.right_mem) hb)
  have huw := mem_singleton_iff.mp (hK ▸ (show u ∈ V(A) ∩ V(B) from ⟨huK.2, huK.1⟩))
  have hxw := mem_singleton_iff.mp (hK ▸ hxK)
  have hwv := mem_singleton_iff.mp (hPsplit ▸ (show w ∈ V(P₁) ∩ V(P₂) from
    ⟨huw ▸ hu, hxw ▸ hx⟩))
  exact hvs.2 (hwv ▸ (show w ∈ V(A) ∩ V(B) from hK.symm ▸ mem_singleton w).2)

private theorem OrderedMinimumBumpRegions.select_exits_disjoint_from_other_single_gate_interiors
    {k r q : ℕ} (R : OrderedMinimumBumpRegions T k r) {w a b : Fin r → V} {P : Fin r → Graph V E}
    (hK : ∀ i, V(R.left i) ∩ V(R.right i) = {w i})
    (hP : ∀ i, IsGraphPathWithEnds T.G (P i) (a i) (b i))
    (hroot : ∀ i, a i ∈ V(R.left i) \ V(R.right i) ∨ b i ∈ V(R.left i) \ V(R.right i))
    (hr : 3 * q ≤ r) :
    ∃ e : Fin q ↪o Fin r, ∀ i j, i ≠ j →
      Disjoint V(P (e i)) (V(R.left (e j)) \ V(R.right (e j))) := by
  classical
  let A (i : Fin r) := V(R.left i) \ V(R.right i)
  let b' (i : Fin r) := if a i ∈ A i then b i else a i
  have contact (i j : Fin r) (hne : i ≠ j) (h : ¬ Disjoint V(P i) (A j)) : b' i ∈ A j := by
    by_cases hi : a i ∈ A i
    · rw [show b' i = b i from ite_eq_left hi]
      by_contra hb
      exact h (disjoint_strict_side_of_single_gate (R.separation j) (hK j) (hP i)
        (Set.disjoint_left.mp (R.disjoint_interiors hne) hi) hb)
    · rw [show b' i = a i from ite_eq_right hi]
      by_contra ha
      exact h (disjoint_strict_side_of_single_gate (R.separation j) (hK j) (hP i)
        ha (Set.disjoint_left.mp (R.disjoint_interiors hne) ((hroot i).resolve_left hi)))
  let f (i : Fin r) := if h : ∃ j, i ≠ j ∧ ¬ Disjoint V(P i) (A j) then h.choose else i
  have hf (i j : Fin r) (hne : i ≠ j) (h : ¬ Disjoint V(P i) (A j)) : f i = j := by
    have hex : ∃ j, i ≠ j ∧ ¬ Disjoint V(P i) (A j) := ⟨j, hne, h⟩
    rw [show f i = hex.choose from dite_eq_left hex]
    by_contra hne'
    exact Set.disjoint_left.mp (R.disjoint_interiors hne')
      (contact i hex.choose hex.choose_spec.1 hex.choose_spec.2) (contact i j hne h)
  obtain ⟨I, _, hI, hsel⟩ := exists_subfamily_avoiding_contacts f Finset.univ
  have hIr : r ≤ 3 * I.card := by simpa only [Finset.card_univ, Fintype.card_fin] using hI
  have hIq : q ≤ I.card := (Nat.mul_le_mul_left_iff (by decide : 0 < 3)).mp (hr.trans hIr)
  let e := I.orderEmbOfCardLe hIq
  refine ⟨e, fun i j hne => ?_⟩
  by_contra h
  exact hsel _ (I.orderEmbOfCardLe_mem hIq i) _ (I.orderEmbOfCardLe_mem hIq j)
    (e.injective.ne hne) (hf _ _ (e.injective.ne hne) h)

/-- Two local feet in disjoint intervals suffice when all exit paths
meet a small transversal. One of the two local orientations is frequent. -/
theorem windmill_or_fan_of_local_feet_and_transversal
    {n q d k : ℕ} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hq : 2 * (102 * (k + 101 * (2 * d)) + 1) ≤ q)
    (l u a b c : Fin q → Fin n) (P Q : Fin q → Graph V E) (hz : z ∈ V(S.G))
    (hinterval : Pairwise fun i j => Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)))
    (hlocal : ∀ i, a i ∈ Icc (l i) (u i) ∧ c i ∈ Icc (l i) (u i))
    (hp : ∀ i, IsBump S (P i) (t (a i)) (t (b i)))
    (hQ : ∀ i, t (c i) ≠ z ∧ IsGraphPathWithEnds S.G (Q i) z (t (c i)) ∧
      V(Q i) ∩ S.Ω.bar ⊆ {z, t (c i)})
    (hdis : ∀ i j, Disjoint V(P i) V(Q j))
    (hQd : Pairwise fun i j => Disjoint (V(Q i) \ {z}) (V(Q j) \ {z}))
    {Z : Set V} (hZG : Z ⊆ V(S.G)) (hZ : Z.ncard ≤ k) (hhit : ∀ i, (V(P i) ∩ Z).Nonempty) :
    (∃ (a c b : Fin 102 → V) (P Q : Fin 102 → Graph V E), IsWindmill S z a c b P Q) ∨ HasFan S 102 := by
  classical
  let m := 102 * (k + 101 * (2 * d)) + 1
  let I := (Finset.univ : Finset (Fin q)).filter fun i => a i < c i
  have hlu (i : Fin q) : l i ≤ u i := (hlocal i).1.1.trans (hlocal i).1.2
  have hl : Function.Injective l := by
    intro i j he
    by_contra hn
    exact Set.disjoint_left.mp (hinterval hn) ⟨le_rfl, hlu i⟩ (he.symm ▸ ⟨le_rfl, hlu j⟩)
  have select (J : Finset (Fin q)) (hJ : m ≤ J.card) :
      ∃ f : Fin m → Fin q, Function.Injective f ∧ (∀ i, f i ∈ J) ∧
        (∀ i j, i < j → u (f i) < l (f j)) := by
    have hcard : m ≤ (J.image l).card := by rwa [Finset.card_image_of_injective _ hl]
    let g := (J.image l).orderEmbOfCardLe hcard
    choose f hf hf' using fun i => Finset.mem_image.mp ((J.image l).orderEmbOfCardLe_mem hcard i)
    have hinj : Function.Injective f := fun i j he =>
      g.injective ((hf' i).symm.trans ((congrArg l he).trans (hf' j)))
    refine ⟨f, hinj, hf, fun i j hij => ?_⟩
    have hlt : l (f i) < l (f j) := by rw [hf' i, hf' j]; exact g.strictMono hij
    by_contra! hn
    exact Set.disjoint_left.mp (hinterval (hinj.ne hij.ne)) ⟨hlt.le, hn⟩ ⟨le_rfl, hlu (f j)⟩
  have hq' : 102 * (k + (102 - 1) * (2 * d)) < m := Nat.lt_succ_self _
  by_cases hI : m ≤ I.card
  · obtain ⟨f, hf, hfI, ho⟩ := select I hI
    exact windmill_or_fan_of_exiting_bump_transversal ht hd (m := 102) (by decide) hq'
      (a ∘ f) (b ∘ f) (c ∘ f) (P ∘ f) (Q ∘ f) hz
      (fun i => (Finset.mem_filter.mp (hfI i)).2)
      (fun i j hij => (hlocal (f i)).2.2.trans_lt ((ho i j hij).trans_le (hlocal (f j)).1.1))
      (fun i => hp (f i)) (fun i => hQ (f i))
      (fun i j => hdis (f i) (f j)) (fun i j hij => hQd (hf.ne hij))
      hZG hZ (fun i => hhit (f i))
  · let J := Iᶜ
    have hJ : m ≤ J.card := by
      rw [show J.card = q - I.card by rw [Finset.card_compl, Fintype.card_fin]]
      omega
    obtain ⟨f, hf, hfJ, ho⟩ := select J hJ
    exact windmill_or_fan_of_leftward_bump_transversal ht hd (m := 102) (by decide) hq'
      (a ∘ f) (b ∘ f) (c ∘ f) (P ∘ f) (Q ∘ f) hz
      (fun i => lt_of_le_of_ne
        (not_lt.mp (fun h => Finset.mem_compl.mp (hfJ i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
        (fun h => Set.disjoint_left.mp (hdis (f i) (f i)) (hp (f i)).1.1.left_mem
          ((show c (f i) = a (f i) from h) ▸ (hQ (f i)).2.1.right_mem)))
      (fun i j hij => (hlocal (f i)).1.2.trans_lt ((ho i j hij).trans_le (hlocal (f j)).2.1))
      (fun i => hp (f i)) (fun i => hQ (f i))
      (fun i j => hdis (f i) (f j)) (fun i j hij => hQd (hf.ne hij))
      hZG hZ (fun i => hhit (f i))

private theorem select_linear_vanes_at_boundary_hub
    {n : ℕ} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (ht : S.IsLinearDecomposition t X) (hz : z ∈ S.Ω.bar)
    (a c b : Fin 19 → Fin n)
    (hcyc : ∀ i, S.Ω.IsClockwiseSeq [z, t (a i), t (c i), t (b i)])
    (hsep : ∀ i j, i < j → ∀ u ∈ ({a i, c i, b i} : Set (Fin n)),
      ∀ v ∈ ({a j, c j, b j} : Set (Fin n)), u < v) :
    ∃ g : Fin 18 ↪o Fin 19, ∀ i, a (g i) < c (g i) ∧ c (g i) < b (g i) := by
  classical
  obtain ⟨k, rfl⟩ := ht.range_t.symm ▸ hz
  let feet (i : Fin 19) : Set (Fin n) := {a i, c i, b i}
  have hne (i : Fin 19) (v : Fin n) (hv : v ∈ feet i) : v ≠ k := by
    intro h
    subst v
    exact (List.nodup_cons.mp (hcyc i).1).1 (by
      rcases hv with e | e | e
      · simp [e]
      · simp [e]
      · simp [mem_singleton_iff.mp e])
  let bad := (Finset.univ : Finset (Fin 19)).filter fun i =>
    (∃ u ∈ feet i, u < k) ∧ ∃ v ∈ feet i, k < v
  have hbad : bad.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
    by_contra h
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    rcases lt_or_gt_of_ne h with hij | hij
    · obtain ⟨u, hu, hku⟩ := hi'.2
      obtain ⟨v, hv, hvk⟩ := hj'.1
      exact (not_lt_of_ge (hvk.trans hku).le) (hsep i j hij u hu v hv)
    · obtain ⟨u, hu, hku⟩ := hj'.2
      obtain ⟨v, hv, hvk⟩ := hi'.1
      exact (not_lt_of_ge (hvk.trans hku).le) (hsep j i hij u hu v hv)
  let good := badᶜ
  have hg : 18 ≤ good.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  let g := good.orderEmbOfCardLe hg
  have interval {u v w : V} (h : S.Ω.IsClockwise3 u v w) : v ∈ S.Ω.interval u w := by
    obtain ⟨huv, _, hvw, _, hv, _⟩ := S.Ω.isClockwise3_iff.mp h
    exact ⟨⟨hv, fun he => he.elim huv.symm hvw⟩, h⟩
  have rank {u v : Fin n} (horder : S.Ω.IsClockwise3 (t k) (t u) (t v))
      (hside : (u < k ∧ v < k) ∨ (k < u ∧ k < v)) : u < v := by
    rcases hside with ⟨hu, _⟩ | ⟨_, hv⟩
    · exact ((mem_interval_iff_indices ht.clockwise_t hu).mp
        (interval (S.Ω.isClockwise3_rotate horder))).1
    · exact ((mem_interval_iff_indices ht.clockwise_t hv).mp (interval horder)).2
  refine ⟨g, fun i => ?_⟩
  let j := g i
  have hj : j ∉ bad := Finset.mem_compl.mp (good.orderEmbOfCardLe_mem hg i)
  have ha : a j ∈ feet j := Or.inl rfl
  have hc : c j ∈ feet j := Or.inr (Or.inl rfl)
  have hb : b j ∈ feet j := Or.inr (Or.inr rfl)
  have side : (∀ u ∈ feet j, u < k) ∨ (∀ u ∈ feet j, k < u) := by
    rcases lt_or_gt_of_ne (hne j _ ha) with h | h
    · exact Or.inl fun u hu => lt_of_le_of_ne (not_lt.mp fun hku =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a j, ha, h⟩, ⟨u, hu, hku⟩⟩)) (hne j _ hu)
    · exact Or.inr fun u hu => lt_of_le_of_ne (not_lt.mp fun huk =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu, huk⟩, ⟨a j, ha, h⟩⟩)) (hne j _ hu).symm
  have hac : S.Ω.IsClockwise3 (t k) (t (a j)) (t (c j)) := (hcyc j).sublist (by simp)
  have hcb : S.Ω.IsClockwise3 (t k) (t (c j)) (t (b j)) := (hcyc j).sublist (by simp)
  exact ⟨rank hac (side.imp (fun h => ⟨h _ ha, h _ hc⟩) fun h => ⟨h _ ha, h _ hc⟩),
    rank hcb (side.imp (fun h => ⟨h _ hc, h _ hb⟩) fun h => ⟨h _ hc, h _ hb⟩)⟩

private theorem windmill_or_fan_of_rooted_cap_supports_aux
    {n r d m : ℕ} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hr : (m - 1) + (m - 1) * (2 * d) +
      6 * (102 * ((m - 1) * (2 * d) + 101 * (2 * d)) + 1) ≤ r)
    (LocalOrder : Fin n → Fin n → Fin n → Prop)
    (select : ∀ a c b : Fin m → Fin n, (∀ i, LocalOrder (a i) (c i) (b i)) →
      (∀ i j, i < j → ∀ u ∈ ({a i, c i, b i} : Set (Fin n)),
        ∀ v ∈ ({a j, c j, b j} : Set (Fin n)), u < v) →
      ∃ g : Fin 18 ↪o Fin m, ∀ i, a (g i) < c (g i) ∧ c (g i) < b (g i))
    (A F : Fin r → Set V)
    (hF : ∀ i, F i ⊆ V(S.G)) (hne : ∀ i, (F i).Nonempty)
    (hAd : Pairwise fun i j => Disjoint (A i) (A j))
    (l u : Fin r → Fin n) (hlud : Pairwise fun i j => Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)))
    (hz : z ∈ V(S.G))
    (hpath : ∀ i v, v ∈ F i → ∃ j ∈ Icc (l i) (u i), ∃ P,
      IsGraphPathWithEnds S.G P v (t j) ∧ V(P) ⊆ F i)
    (hvane : ∀ i, ∃ (a c b : Fin n) (P Q : Graph V E),
      LocalOrder a c b ∧ IsBump S P (t a) (t b) ∧ z ∉ V(P) ∧
      t c ≠ z ∧ IsGraphPathWithEnds S.G Q z (t c) ∧ V(Q) ∩ S.Ω.bar ⊆ {z, t c} ∧
      Disjoint V(P) V(Q) ∧ V(P) ∪ (V(Q) \ {z}) ⊆ F i)
    (hexit : ∀ i Y, (F i ∩ Y).Nonempty → Disjoint (A i) Y →
      ∃ (a b c : Fin n) (P Q : Graph V E) (j : Option (Fin r)),
        a ∈ Icc (l i) (u i) ∧ c ∈ Icc (l i) (u i) ∧ IsBump S P (t a) (t b) ∧ z ∉ V(P) ∧
        t c ≠ z ∧ IsGraphPathWithEnds S.G Q z (t c) ∧ V(Q) ∩ S.Ω.bar ⊆ {z, t c} ∧
        Disjoint V(P) V(Q) ∧ V(Q) \ {z} ⊆ A i ∧ (V(P) ∩ Y).Nonempty ∧
        ∀ k, k ≠ i → j ≠ some k → Disjoint V(P) (A k)) :
    (∃ m : ℕ, 18 ≤ m ∧ ∃ (a c b : Fin m → V) (P Q : Fin m → Graph V E),
      IsWindmill S z a c b P Q) ∨ HasFan S 102 := by
  classical
  let k := (m - 1) * (2 * d)
  rcases separated_rooted_supports_or_small_transversal (m := m) ht hd F hF hne
    l u hlud hpath with ⟨e, _, he⟩ | ⟨J, Y, hJ, hY, hYc, hy⟩
  · left
    choose a c b P Q ho hp hpz hcz hQ hQb hd' hPF using fun i => hvane (e i)
    have sep : ∀ {i j : Fin m}, i ≠ j → Disjoint (F (e i)) (F (e j)) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun v hi hj => ?_
      obtain ⟨p, hp⟩ := some_bag_contains ht (hF (e i) hi)
      rcases lt_or_gt_of_ne hij with h | h
      · exact (lt_irrefl p) (he i j h p p ⟨v, hi, hp⟩ ⟨v, hj, hp⟩)
      · exact (lt_irrefl p) (he j i h p p ⟨v, hj, hp⟩ ⟨v, hi, hp⟩)
    have hPs (i : Fin m) : V(P i) ⊆ F (e i) := subset_union_left.trans (hPF i)
    have hQs (i : Fin m) : V(Q i) \ {z} ⊆ F (e i) := subset_union_right.trans (hPF i)
    have foot (i : Fin m) {j : Fin n} (hj : j ∈ ({a i, c i, b i} : Set (Fin n))) :
        (F (e i) ∩ V(X j)).Nonempty := by
      rcases hj with rfl | rfl | h
      · exact ⟨_, hPs i (hp i).1.1.left_mem, ht.mem_vertexSet _⟩
      · exact ⟨_, hQs i ⟨(hQ i).right_mem, hcz i⟩, ht.mem_vertexSet _⟩
      · obtain rfl := mem_singleton_iff.mp h
        exact ⟨_, hPs i (hp i).1.1.right_mem, ht.mem_vertexSet _⟩
    obtain ⟨g, hg⟩ := select a c b ho
      (fun i j hij u hu v hv => he i j hij u v (foot i hu) (foot j hv))
    refine ⟨18, le_rfl, _, _, _, _, _,
      windmill_of_separated_spokes_between_bump_ends ht (a ∘ g) (b ∘ g) (c ∘ g) (P ∘ g) (Q ∘ g) hz hg
        (fun i => ⟨hp (g i), hpz (g i)⟩) (fun i => ⟨hcz (g i), hQ (g i), hQb (g i)⟩) ?_
        (fun i j hij => (sep (g.injective.ne hij)).mono (hPs (g i)) (hPs (g j))) ?_
        (fun i j hij => (sep (g.injective.ne hij)).mono (hQs (g i)) (hQs (g j)))⟩
    · intro i j hij
      exact he _ _ (g.strictMono hij) _ _ (foot (g i) (Or.inr (Or.inr rfl))) (foot (g j) (Or.inl rfl))
    · intro i j
      by_cases h : i = j
      · exact h ▸ hd' (g i)
      · exact Set.disjoint_left.mpr fun v hP hQ =>
          Set.disjoint_left.mp (sep (g.injective.ne h))
            (hPs (g i) hP) (hQs (g j) ⟨hQ, fun hv => hpz (g i) (hv ▸ hP)⟩)
  · let K := Finset.univ.filter fun i => ¬ Disjoint (A i) Y
    have hK : K.card ≤ k := by
      have choose_b (i : K) : ∃ b, b ∈ A i.val ∩ Y := by
        exact not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp i.property).2
      choose b hb using choose_b
      have hbi : Function.Injective b := by
        intro i j h
        by_contra hij
        exact Set.disjoint_left.mp (hAd (fun h => hij (Subtype.ext h))) (hb i).1 (h ▸ (hb j).1)
      have hbY := ncard_le_ncard (show range b ⊆ Y from range_subset_iff.mpr fun i => (hb i).2)
        (S.finite_V.subset hY)
      rw [ncard_range_of_injective hbi, Nat.card_eq_fintype_card, Fintype.card_coe] at hbY
      exact hbY.trans hYc
    let C := (J ∪ K)ᶜ
    have hCJ (i : C) : i.val ∉ J := fun h => (Finset.mem_compl.mp i.property) (Finset.mem_union_left _ h)
    have hCK (i : C) : Disjoint (A i.val) Y := by
      by_contra h
      exact (Finset.mem_compl.mp i.property) (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hCc : 6 * (102 * (k + 101 * (2 * d)) + 1) ≤ C.card := by
      have hu := Finset.card_union_le J K
      change _ ≤ ((J ∪ K)ᶜ).card
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    choose a b c P Q bad ha hc hp hpz hcz hQ hQb hPQ hQA hPY hPA using
      fun i : C => hexit i.val Y (hy _ (hCJ i)) (hCK i)
    let contact (i : Fin r) : Fin r :=
      if h : i ∈ C then (bad ⟨i, h⟩).getD i else i
    obtain ⟨D, hDC, hD, havo⟩ := exists_subfamily_avoiding_contacts contact C
    let q := 2 * (102 * (k + 101 * (2 * d)) + 1)
    have hqD : q ≤ D.card := by dsimp [q]; omega
    let e := D.orderEmbOfCardLe hqD
    have he (i : Fin q) : e i ∈ D := D.orderEmbOfCardLe_mem hqD i
    let g (i : Fin q) : C := ⟨e i, hDC (he i)⟩
    have hqd : ∀ i j, Disjoint V(P (g i)) V(Q (g j)) := by
      intro i j
      by_cases h : i = j
      · exact h ▸ hPQ (g i)
      · have hne := e.injective.ne h
        have hbad : bad (g i) ≠ some (e j) := by
          intro hb
          apply havo (e i) (he i) (e j) (he j) hne
          simp only [contact, dite_eq_left (g i).property, g, hb, Option.getD_some]
        exact Set.disjoint_left.mpr fun v hv hq =>
          Set.disjoint_left.mp (hPA (g i) (e j) hne.symm hbad) hv
            (hQA (g j) ⟨hq, fun h => hpz (g i) (h ▸ hv)⟩)
    rcases windmill_or_fan_of_local_feet_and_transversal ht hd (d := d) (k := k)
        (show 2 * (102 * (k + 101 * (2 * d)) + 1) ≤ q from le_rfl)
        (l ∘ e) (u ∘ e) (a ∘ g) (b ∘ g) (c ∘ g) (P ∘ g) (Q ∘ g) hz
        (fun i j hij => hlud (e.injective.ne hij)) (fun i => ⟨ha (g i), hc (g i)⟩)
        (fun i => hp (g i)) (fun i => ⟨hcz (g i), hQ (g i), hQb (g i)⟩) hqd
        (fun i j hij => (hAd (e.injective.ne hij)).mono (hQA (g i)) (hQA (g j)))
        hY hYc (fun i => hPY (g i)) with
      ⟨a, c, b, P, Q, hw⟩ | hf
    · exact Or.inl ⟨102, by decide, a, c, b, P, Q, hw⟩
    · exact Or.inr hf

/-- Projected vanes in separated supports give a windmill. In the other
case a bounded transversal meets exterior arms in enough caps to use
their two local feet. -/
theorem windmill_or_fan_of_rooted_cap_supports
    {n r d : ℕ} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hr : 17 + 34 * d + 6 * (102 * (34 * d + 101 * (2 * d)) + 1) ≤ r)
    (A F : Fin r → Set V)
    (hF : ∀ i, F i ⊆ V(S.G)) (hne : ∀ i, (F i).Nonempty)
    (hAd : Pairwise fun i j => Disjoint (A i) (A j))
    (l u : Fin r → Fin n) (hlud : Pairwise fun i j => Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)))
    (hz : z ∈ V(S.G))
    (hpath : ∀ i v, v ∈ F i → ∃ j ∈ Icc (l i) (u i), ∃ P,
      IsGraphPathWithEnds S.G P v (t j) ∧ V(P) ⊆ F i)
    (hvane : ∀ i, ∃ (a c b : Fin n) (P Q : Graph V E),
      a < c ∧ c < b ∧ IsBump S P (t a) (t b) ∧ z ∉ V(P) ∧
      t c ≠ z ∧ IsGraphPathWithEnds S.G Q z (t c) ∧ V(Q) ∩ S.Ω.bar ⊆ {z, t c} ∧
      Disjoint V(P) V(Q) ∧ V(P) ∪ (V(Q) \ {z}) ⊆ F i)
    (hexit : ∀ i Y, (F i ∩ Y).Nonempty → Disjoint (A i) Y →
      ∃ (a b c : Fin n) (P Q : Graph V E) (j : Option (Fin r)),
        a ∈ Icc (l i) (u i) ∧ c ∈ Icc (l i) (u i) ∧ IsBump S P (t a) (t b) ∧ z ∉ V(P) ∧
        t c ≠ z ∧ IsGraphPathWithEnds S.G Q z (t c) ∧ V(Q) ∩ S.Ω.bar ⊆ {z, t c} ∧
        Disjoint V(P) V(Q) ∧ V(Q) \ {z} ⊆ A i ∧ (V(P) ∩ Y).Nonempty ∧
        ∀ k, k ≠ i → j ≠ some k → Disjoint V(P) (A k)) :
    (∃ m : ℕ, 18 ≤ m ∧ ∃ (a c b : Fin m → V) (P Q : Fin m → Graph V E),
      IsWindmill S z a c b P Q) ∨ HasFan S 102 := by
  refine windmill_or_fan_of_rooted_cap_supports_aux (m := 18) ht hd ?_
    (fun a c b => a < c ∧ c < b) ?_ A F hF hne hAd l u hlud hz hpath ?_ hexit
  · simpa only [show (18 : ℕ) - 1 = 17 by decide, show 17 * (2 * d) = 34 * d by omega] using hr
  · exact fun _ _ _ h _ => ⟨OrderEmbedding.ofStrictMono id strictMono_id, h⟩
  · intro i
    obtain ⟨a, c, b, P, Q, hac, hcb, h⟩ := hvane i
    exact ⟨a, c, b, P, Q, ⟨hac, hcb⟩, h⟩

/-- For a boundary hub, the projection uses the actual cyclic order.
Among nineteen separated supports, at most one straddles the hub in
the linear enumeration. -/
theorem windmill_or_fan_of_rooted_cap_supports_at_boundary_hub
    {n r d : ℕ} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hr : 18 + 36 * d + 6 * (102 * (36 * d + 101 * (2 * d)) + 1) ≤ r)
    (A F : Fin r → Set V)
    (hF : ∀ i, F i ⊆ V(S.G)) (hne : ∀ i, (F i).Nonempty)
    (hAd : Pairwise fun i j => Disjoint (A i) (A j))
    (l u : Fin r → Fin n) (hlud : Pairwise fun i j => Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)))
    (hz : z ∈ S.Ω.bar)
    (hpath : ∀ i v, v ∈ F i → ∃ j ∈ Icc (l i) (u i), ∃ P,
      IsGraphPathWithEnds S.G P v (t j) ∧ V(P) ⊆ F i)
    (hvane : ∀ i, ∃ (a c b : Fin n) (P Q : Graph V E),
      S.Ω.IsClockwiseSeq [z, t a, t c, t b] ∧ IsBump S P (t a) (t b) ∧ z ∉ V(P) ∧
      t c ≠ z ∧ IsGraphPathWithEnds S.G Q z (t c) ∧ V(Q) ∩ S.Ω.bar ⊆ {z, t c} ∧
      Disjoint V(P) V(Q) ∧ V(P) ∪ (V(Q) \ {z}) ⊆ F i)
    (hexit : ∀ i Y, (F i ∩ Y).Nonempty → Disjoint (A i) Y →
      ∃ (a b c : Fin n) (P Q : Graph V E) (j : Option (Fin r)),
        a ∈ Icc (l i) (u i) ∧ c ∈ Icc (l i) (u i) ∧ IsBump S P (t a) (t b) ∧ z ∉ V(P) ∧
        t c ≠ z ∧ IsGraphPathWithEnds S.G Q z (t c) ∧ V(Q) ∩ S.Ω.bar ⊆ {z, t c} ∧
        Disjoint V(P) V(Q) ∧ V(Q) \ {z} ⊆ A i ∧ (V(P) ∩ Y).Nonempty ∧
        ∀ k, k ≠ i → j ≠ some k → Disjoint V(P) (A k)) :
    (∃ m : ℕ, 18 ≤ m ∧ ∃ (a c b : Fin m → V) (P Q : Fin m → Graph V E),
      IsWindmill S z a c b P Q) ∨ HasFan S 102 := by
  refine windmill_or_fan_of_rooted_cap_supports_aux (m := 19) ht hd ?_
    (fun a c b => S.Ω.IsClockwiseSeq [z, t a, t c, t b])
    (select_linear_vanes_at_boundary_hub ht hz) A F hF hne hAd l u hlud
    (S.bar_subset hz) hpath hvane hexit
  simpa only [show (19 : ℕ) - 1 = 18 by decide, show 18 * (2 * d) = 36 * d by omega] using hr

private theorem windmill_or_fan_of_bracketed_exits_with_local_end
    {n q d : ℕ} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hq : 2 * (102 * (34 * d + 101 * (2 * d)) + 1) ≤ q)
    (l u a b c : Fin q → Fin n) (P Q : Fin q → Graph V E) (hz : z ∈ V(S.G))
    (hinterval : Pairwise fun i j => Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)))
    (hlocal : ∀ i, (a i ∈ Icc (l i) (u i) ∨ b i ∈ Icc (l i) (u i)) ∧ c i ∈ Icc (l i) (u i))
    (horder : ∀ i, a i < c i ∧ c i < b i)
    (hp : ∀ i, IsBump S (P i) (t (a i)) (t (b i)) ∧ z ∉ V(P i))
    (hQ : ∀ i, t (c i) ≠ z ∧ IsGraphPathWithEnds S.G (Q i) z (t (c i)) ∧
      V(Q i) ∩ S.Ω.bar ⊆ {z, t (c i)})
    (hdis : ∀ i j, Disjoint V(P i) V(Q j))
    (hQd : Pairwise fun i j => Disjoint (V(Q i) \ {z}) (V(Q j) \ {z})) :
    (∃ m : ℕ, 18 ≤ m ∧ ∃ (a c b : Fin m → V) (P Q : Fin m → Graph V E),
      IsWindmill S z a c b P Q) ∨ HasFan S 102 := by
  classical
  rcases windmill_or_transversal_of_spokes_between_bump_ends ht hd (m := 18)
      a b c P Q hz horder hp hQ hdis hQd with ⟨_, hw⟩ | ⟨Z, hZG, hZ, hhit⟩
  · exact Or.inl ⟨18, le_rfl, _, _, _, _, _, hw⟩
  let a' (i : Fin q) := if a i ∈ Icc (l i) (u i) then a i else b i
  let b' (i : Fin q) := if a i ∈ Icc (l i) (u i) then b i else a i
  have ha' (i : Fin q) : a' i ∈ Icc (l i) (u i) := by
    by_cases h : a i ∈ Icc (l i) (u i)
    · simpa only [a', ite_eq_left h] using h
    · simpa only [a', ite_eq_right h] using (hlocal i).1.resolve_left h
  have hP' (i : Fin q) : IsBump S (P i) (t (a' i)) (t (b' i)) := by
    by_cases h : a i ∈ Icc (l i) (u i)
    · simpa only [a', b', ite_eq_left h] using (hp i).1
    · simpa only [a', b', ite_eq_right h] using
        (show IsBump S (P i) (t (b i)) (t (a i)) from
          ⟨(hp i).1.1.symm S, (hp i).1.2.trans (pair_comm _ _).subset⟩)
  have hZ' : Z.ncard ≤ 34 * d := by simpa [Nat.mul_comm, Nat.mul_assoc] using hZ
  rcases windmill_or_fan_of_local_feet_and_transversal ht hd hq l u a' b' c P Q hz
      hinterval (fun i => ⟨ha' i, (hlocal i).2⟩) hP' hQ hdis hQd hZG hZ' hhit with
    ⟨a, c, b, P, Q, h⟩ | h
  · exact Or.inl ⟨102, by decide, a, c, b, P, Q, h⟩
  · exact Or.inr h

private theorem exists_clockwise_interval_split {n : ℕ} {t : Fin n → V}
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = S.Ω.bar)
    {l u : Fin n} (hlu : l ≤ u) :
    ∃ L F G : List V, S.Ω.IsClockwiseSeq (L ++ (G ++ F)) ∧ {v | v ∈ L ++ (G ++ F)} = S.Ω.bar ∧
      {v | v ∈ L} = t '' Icc l u ∧ F ++ (L ++ G) = List.ofFn t := by
  let B := List.ofFn t
  let L := (B.drop l.val).take (u.val + 1 - l.val)
  let A := B.take l.val
  let D := B.drop (u.val + 1)
  have hD : D = (B.drop l.val).drop (u.val + 1 - l.val) := by
    rw [List.drop_drop]
    exact congrArg (fun k => B.drop k) (by omega)
  have htail : L ++ D = B.drop l.val := by
    rw [hD]
    exact List.take_append_drop _ _
  have hwhole : A ++ (L ++ D) = B := by
    rw [htail]
    exact List.take_append_drop _ _
  refine ⟨L, A, D, ?_, ?_, ?_, hwhole⟩
  · rw [← List.append_assoc]
    exact (show S.Ω.IsClockwiseSeq (A ++ (L ++ D)) from hwhole.symm ▸ ht).append_comm
  · rw [← hbar, ← show {v | v ∈ B} = range t by ext v; exact List.mem_ofFn]
    rw [← hwhole]
    ext v
    simp only [List.mem_append, mem_ofPred_eq]
    tauto
  · ext v
    have hlen : L.length = u.val + 1 - l.val := by
      simp only [L, B, List.length_take, List.length_drop, List.length_ofFn]
      omega
    constructor
    · intro hv
      obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hv
      let k : Fin n := ⟨l.val + j, by omega⟩
      refine ⟨k, ⟨by change l.val ≤ l.val + j; omega, by change l.val + j ≤ u.val; omega⟩, ?_⟩
      simpa only [L, B, List.getElem_take, List.getElem_drop, List.getElem_ofFn, k] using he
    · rintro ⟨j, hj, rfl⟩
      have hlj : l.val ≤ j.val := hj.1
      have hju : j.val ≤ u.val := hj.2
      have hjL : j.val - l.val < L.length := by omega
      apply List.mem_iff_getElem.mpr
      refine ⟨j.val - l.val, hjL, ?_⟩
      simp only [L, B, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      apply congrArg t
      apply Fin.ext
      change l.val + (j.val - l.val) = j.val
      omega

/-- Many one-gate caps sharing an interior attachment either descend or
give a liftable large configuration, including with off-perimeter neighbours. -/
theorem OrderedMinimumBumpRegions.strict_truncation_or_windmill_or_fan_of_single_gates
    {k r n d : ℕ} (R : OrderedMinimumBumpRegions T k r)
    {Z : Set V} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hzΩ : z ∉ S.Ω.bar) (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (ha : ∀ i, regionInteriorAttachments S (R.left i) (R.right i) Z ⊆ {z})
    (hK : ∀ i, ∃ w ∉ S.Ω.bar, V(R.left i) ∩ V(R.right i) = {w})
    (hr : 6 * (102 * (34 * d + 101 * (2 * d)) + 1) + Z.ncard + 1 ≤ r) :
    (∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧ V(W.G).ncard < V(S.G).ncard) ∨
    (∃ m : ℕ, 18 ≤ m ∧ ∃ (a c b : Fin m → V) (P Q : Fin m → Graph V E),
      IsWindmill S z a c b P Q) ∨ HasFan S 102 := by
  classical
  let q := 102 * (34 * d + 101 * (2 * d)) + 1
  obtain ⟨e, l, u, hI, hId⟩ := R.select_full_boundary_intervals (m := 6 * q) hZ hΩ
    ht.clockwise_t ht.range_t hr
  let R' := R.select e
  have hroots (i : Fin (6 * q)) : R'.roots i = t '' Icc (l i) (u i) := (hI i).2
  have hzZ := (hz (e 0)).1
  choose w hwb hww using fun i : Fin (6 * q) => hK (e i)
  let filter := fun v : V => decide (v ∈ T.Ω.bar)
  let F := (List.ofFn t).filter filter
  have memF (v : V) : v ∈ F ↔ v ∈ T.Ω.bar := by
    simp only [F, filter, List.mem_filter, decide_eq_true_eq]
    refine and_iff_right_of_imp ?_
    intro hv
    have hv' : v ∈ range t := ht.range_t.symm ▸ hΩ.bar_subset hv
    exact List.mem_ofFn.mpr hv'
  have hF : T.Ω.IsClockwiseSeq (List.ofFn F.get) := by
    rw [List.ofFn_get]
    exact hΩ.isClockwiseSeq_iff.mpr ⟨fun v hv => (memF v).mp hv,
      ht.clockwise_t.sublist List.filter_sublist⟩
  have hFbar : range F.get = T.Ω.bar := by
    ext v
    exact List.mem_iff_get.symm.trans (memF v)
  obtain ⟨U, hUG, hUΩ, hUcw, _, hUnc⟩ :=
    exists_attachment_society_at_boundary_cut hF hFbar hTG hzZ (hZ hzZ) hnc
  have hUenum : U.Ω.IsClockwiseSeq (z :: F) := by
    simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_get] using hUcw
  have hUbar : {v | v ∈ z :: F} = U.Ω.bar := by
    rw [hUΩ]
    ext v
    simpa only [mem_ofPred_eq,List.mem_cons, mem_insert_iff] using or_congr Iff.rfl (memF v)
  obtain ⟨g, hg⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp
    (List.filter_sublist (p := filter) (l := List.ofFn t))
  let j : Fin F.length ↪o Fin n := g.trans (Fin.castOrderIso (List.length_ofFn (f := t))).toOrderEmbedding
  have hj (i : Fin F.length) : t (j i) = F.get i := by
    calc
      t (j i) = (List.ofFn t).get (g i) := by rw [List.get_ofFn]; exact congrArg t (Fin.ext rfl)
      _ = F.get i := (hg i).symm
  have rank {a c b : V} (ha : a ∈ T.Ω.bar) (hc : c ∈ T.Ω.bar) (hb : b ∈ T.Ω.bar)
      (hor : U.Ω.IsClockwiseSeq [z, a, c, b]) :
      ∃ ai ci bi : Fin n, t ai = a ∧ t ci = c ∧ t bi = b ∧ ai < ci ∧ ci < bi := by
    obtain ⟨ai, rfl⟩ := hFbar.symm ▸ ha
    obtain ⟨ci, rfl⟩ := hFbar.symm ▸ hc
    obtain ⟨bi, rfl⟩ := hFbar.symm ▸ hb
    have hl : ai.succ < ci.succ := zero_index_clockwise_lt hUcw (hor.sublist (by simp))
    have hr : ci.succ < bi.succ := zero_index_clockwise_lt hUcw (hor.sublist (by simp))
    exact ⟨j ai, j ci, j bi, hj ai, hj ci, hj bi,
      j.strictMono (Fin.succ_lt_succ_iff.mp hl), j.strictMono (Fin.succ_lt_succ_iff.mp hr)⟩
  by_cases hsmall : ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧ V(W.G).ncard < V(S.G).ncard
  · exact Or.inl hsmall
  right
  have vane (i : Fin (6 * q)) : ∃ (a c b : Fin n) (P Q : Graph V E),
      a < c ∧ c < b ∧ (a ∈ Icc (l i) (u i) ∨ b ∈ Icc (l i) (u i)) ∧ c ∈ Icc (l i) (u i) ∧
      IsBump T P (t a) (t b) ∧ IsGraphPathWithEnds S.G Q z (t c) ∧
      V(Q) ∩ S.Ω.bar ⊆ {z, t c} ∧ V(Q) \ {z} ⊆ V(R'.left i) \ V(R'.right i) ∧ Disjoint V(P) V(Q) := by
    obtain ⟨L, F₁, F₂, hLorder, hLbar, hLset, hwhole⟩ :=
      exists_clockwise_interval_split ht.clockwise_t ht.range_t (hI i).1
    have hLr : {v | v ∈ L} = R'.roots i := hLset.trans (hroots i).symm
    have hLfil : L.filter filter = L := List.filter_eq_self.mpr fun v hv =>
      decide_eq_true (R'.roots_boundary i (hLr ▸ (show v ∈ {w | w ∈ L} from hv)))
    have hsplit : F = F₁.filter filter ++ L ++ F₂.filter filter := by
      change (List.ofFn t).filter filter = _
      rw [← hwhole, List.filter_append, List.filter_append, hLfil, List.append_assoc]
    obtain ⟨a, b, c, P, Q, hloc, hcr, hp, hQ, hQb, hQA, hPQ, hor⟩ :=
      (R'.strict_truncation_or_bracketed_single_gate i hc hZ hTG hΩ (hz (e i))
        hzΩ (ha (e i)) (hww i) (hwb i) hUG hUΩ hUnc (hsplit ▸ hUenum)
        (hsplit ▸ hUbar) hLorder hLbar hLr).resolve_left hsmall
    obtain ⟨a', c', b', ha', hc', hb', hac, hcb⟩ :=
      rank hp.1.2.2.1 (R'.roots_boundary i hcr) hp.1.2.2.2 hor
    have idx {u' : Fin n} (hv : t u' ∈ R'.roots i) : u' ∈ Icc (l i) (u i) := by
      obtain ⟨j', hj', he⟩ := hroots i ▸ hv
      exact ht.injective_t he ▸ hj'
    refine ⟨a', c', b', P, Q, hac, hcb, hloc.imp (fun h => idx (ha'.symm ▸ h)) (fun h => idx (hb'.symm ▸ h)),
      idx (hc'.symm ▸ hcr), ?_, ?_, ?_, hQA, hPQ⟩
    · simpa only [ha', hb'] using hp
    · simpa only [hc'] using hQ
    · simpa only [hc'] using hQb
  choose a c b P Q hac hcb hab hci hp hQ hQb hQA hPQ using vane
  have hStrict {v : V} {i : Fin (6 * q)} (hv : v ∈ R'.roots i) :
      v ∈ V(R'.left i) \ V(R'.right i) := by
    refine ⟨R'.roots_left i hv, fun hr => ?_⟩
    have he := mem_singleton_iff.mp (hww i ▸
      (show v ∈ V(R'.left i) ∩ V(R'.right i) from ⟨R'.roots_left i hv, hr⟩))
    exact hwb i (he ▸ hΩ.bar_subset (R'.roots_boundary i hv))
  have hlocal (i : Fin (6 * q)) :
      t (a i) ∈ V(R'.left i) \ V(R'.right i) ∨ t (b i) ∈ V(R'.left i) \ V(R'.right i) :=
    (hab i).imp (fun h => hStrict ((hroots i).symm ▸ mem_image_of_mem t h))
      (fun h => hStrict ((hroots i).symm ▸ mem_image_of_mem t h))
  obtain ⟨g, hg⟩ := R'.select_exits_disjoint_from_other_single_gate_interiors hww
    (fun i => (hp i).1.1) hlocal (q := 2 * q) (by omega)
  have hPz (i : Fin (6 * q)) : z ∉ V(P i) := fun hv =>
    (show z ∈ V(deleteVertices S.G Z) from hTG ▸ (hp i).1.1.le.vertexSet_mono hv).2 hzZ
  have hS (i : Fin (6 * q)) : IsBump S (P i) (t (a i)) (t (b i)) := by
    refine ⟨⟨(hp i).1.1.mono (hTG ▸ deleteVertices_le _ _), (hp i).1.2.1,
      hΩ.bar_subset (hp i).1.2.2.1, hΩ.bar_subset (hp i).1.2.2.2⟩, ?_⟩
    intro v hv
    exact (hp i).2 ⟨hv.1, hΩ.1.symm ▸ ⟨hv.2,
      (show v ∈ V(deleteVertices S.G Z) from hTG ▸ (hp i).1.1.le.vertexSet_mono hv.1).2⟩⟩
  exact windmill_or_fan_of_bracketed_exits_with_local_end ht hd le_rfl
    (l ∘ g) (u ∘ g) (a ∘ g) (b ∘ g) (c ∘ g) (P ∘ g) (Q ∘ g) (hZ hzZ)
    (fun i j hij => hId (g.injective.ne hij)) (fun i => ⟨hab (g i), hci (g i)⟩)
    (fun i => ⟨hac (g i), hcb (g i)⟩) (fun i => ⟨hS (g i), hPz (g i)⟩)
    (fun i => ⟨fun e => hzΩ (e ▸ ht.range_t ▸ mem_range_self (c (g i))), hQ (g i), hQb (g i)⟩)
    (fun i j => by
      by_cases h : i = j
      · exact h ▸ hPQ (g i)
      · exact Set.disjoint_left.mpr fun v hv hq =>
          Set.disjoint_left.mp (hg i j h) hv (hQA (g j) ⟨hq, fun e => hPz (g i) (e ▸ hv)⟩))
    (fun i j hij => (R'.disjoint_interiors (g.injective.ne hij)).mono (hQA (g i)) (hQA (g j)))

private theorem windmill_or_fan_of_projected_cap_arms
    {r n d m : ℕ} {Z : Set V} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hr : (m - 1) + (m - 1) * (2 * d) +
      6 * (102 * ((m - 1) * (2 * d) + 101 * (2 * d)) + 1) ≤ r)
    (LocalOrder : Fin n → Fin n → Fin n → Prop)
    (select : ∀ a c b : Fin m → Fin n, (∀ i, LocalOrder (a i) (c i) (b i)) →
      (∀ i j, i < j → ∀ u ∈ ({a i, c i, b i} : Set (Fin n)),
        ∀ v ∈ ({a j, c j, b j} : Set (Fin n)), u < v) →
      ∃ g : Fin 18 ↪o Fin m, ∀ i, a (g i) < c (g i) ∧ c (g i) < b (g i))
    (A B : Fin r → Graph V E) (hA : ∀ i, A i ≤ T.G)
    (hAd : Pairwise fun i j => Disjoint V(A i) V(A j))
    (l u : Fin r → Fin n) (hlu : ∀ i, l i ≤ u i)
    (hlud : Pairwise fun i j => Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)))
    (hroots : ∀ i, t '' Icc (l i) (u i) ⊆ V(A i) ∩ T.Ω.bar)
    (hz : z ∈ Z)
    (pathA : ∀ i v, v ∈ V(A i) →
      ∃ j ∈ Icc (l i) (u i), ∃ P, IsGraphPathWithEnds T.G P v (t j) ∧ V(P) ⊆ V(A i))
    (f : Fin r → V → V) (M : Fin r → V → Graph V E) (contact : Fin r → V → Option (Fin r))
    (hM : ∀ i w, w ∈ V(A i) ∩ V(B i) → f i w ∈ T.Ω.bar ∧
      IsGraphPathWithEnds T.G (M i w) w (f i w) ∧ V(M i w) ∩ V(A i) = {w} ∧
      V(M i w) ∩ T.Ω.bar = {f i w} ∧
      ∀ j, j ≠ i → contact i w ≠ some j → Disjoint V(M i w) V(A j))
    (hin : ∀ i w, w ∈ V(A i) ∩ V(B i) → w ∉ T.Ω.bar →
      ∃ (a c : Fin n) (P Q : Graph V E), a ∈ Icc (l i) (u i) ∧ c ∈ Icc (l i) (u i) ∧
        IsGraphPathWithEnds (A i) P (t a) w ∧ V(P) ∩ T.Ω.bar ⊆ {t a} ∧
        IsGraphPathWithEnds S.G Q z (t c) ∧ V(Q) ∩ S.Ω.bar ⊆ {z, t c} ∧
        V(Q) \ {z} ⊆ V(A i) \ V(B i) ∧ Disjoint V(P) V(Q))
    (hvane : ∀ i, ∃ (a c b : Fin n) (P Q : Graph V E),
      LocalOrder a c b ∧ IsBump S P (t a) (t b) ∧ z ∉ V(P) ∧ t c ≠ z ∧
      IsGraphPathWithEnds S.G Q z (t c) ∧ V(Q) ∩ S.Ω.bar ⊆ {z, t c} ∧
      Disjoint V(P) V(Q) ∧ V(P) ∪ (V(Q) \ {z}) ⊆
        V(A i) ∪ ⋃ w : ↥(V(A i) ∩ V(B i)), V(M i w)) :
    (∃ m : ℕ, 18 ≤ m ∧ ∃ (a c b : Fin m → V) (P Q : Fin m → Graph V E),
      IsWindmill S z a c b P Q) ∨ HasFan S 102 := by
  classical
  have hTS : T.G ≤ S.G := hTG ▸ deleteVertices_le _ _
  have hzT : z ∉ V(T.G) := fun h => (hTG ▸ h : z ∈ V(deleteVertices S.G Z)).2 hz
  let K (i : Fin r) := V(A i) ∩ V(B i)
  let F (i : Fin r) := V(A i) ∪ ⋃ w : K i, V(M i w)
  have hF (i : Fin r) : F i ⊆ V(S.G) := by
    rintro v (hv | hv)
    · exact hTS.vertexSet_mono ((hA i).vertexSet_mono hv)
    · obtain ⟨w, hw⟩ := mem_iUnion.mp hv
      exact hTS.vertexSet_mono ((hM i w w.property).2.1.le.vertexSet_mono hw)
  have hne (i : Fin r) : (F i).Nonempty :=
    ⟨t (l i), Or.inl (hroots i ⟨l i, ⟨le_rfl, hlu i⟩, rfl⟩).1⟩
  have paths (i : Fin r) (v : V) (hv : v ∈ F i) :
      ∃ j ∈ Icc (l i) (u i), ∃ P, IsGraphPathWithEnds S.G P v (t j) ∧ V(P) ⊆ F i := by
    rcases hv with hv | hv
    · obtain ⟨j, hj, P, hp, hPA⟩ := pathA i v hv
      exact ⟨j, hj, P, hp.mono hTS, hPA.trans subset_union_left⟩
    · obtain ⟨w, hw⟩ := mem_iUnion.mp hv
      have hMw := (hM i w w.property).2
      obtain ⟨v', hv', L, hLM, hpL, _, _⟩ := hMw.1.exists_first_hit
        (show (V(M i w) ∩ ({v} : Set V)).Nonempty from ⟨v, hw, mem_singleton v⟩)
      have hvv := mem_singleton_iff.mp hv'.2
      subst v'
      obtain ⟨j, hj, P, hp, hPA⟩ := pathA i w w.property.1
      have hmeet : V(L) ∩ V(P) = {w.val} :=
        (show V(L) ∩ V(P) ⊆ {w.val} from
          fun _ h => hMw.2.1 ▸ ⟨hLM.vertexSet_mono h.1, hPA h.2⟩).antisymm
          (singleton_subset_iff.mpr ⟨hpL.left_mem, hp.left_mem⟩)
      refine ⟨j, hj, subgraphUnion S.G L P,
        ((hpL.mono (hMw.1.le.trans hTS)).symm).subgraphUnion (hp.mono hTS) hmeet, ?_⟩
      rw [vertexSet_subgraphUnion]
      exact union_subset (hLM.vertexSet_mono.trans
        (fun _ h => Or.inr (mem_iUnion.mpr ⟨w, h⟩))) (hPA.trans subset_union_left)
  refine windmill_or_fan_of_rooted_cap_supports_aux ht hd hr LocalOrder select
    (fun i => V(A i)) F hF hne hAd l u hlud (hZ hz) paths hvane (fun i Y hFY hAY => ?_)
  obtain ⟨v, hvF, hvY⟩ := hFY
  obtain ⟨w, hw⟩ := mem_iUnion.mp (hvF.resolve_left (fun h => Set.disjoint_left.mp hAY h hvY))
  have hMw := hM i w w.property
  have hwbar : w.val ∉ T.Ω.bar := by
    intro hwb
    have he : w.val = f i w := mem_singleton_iff.mp
      (hMw.2.2.2.1 ▸ ⟨hMw.2.1.left_mem, hwb⟩)
    have hp : IsGraphPathWithEnds T.G (M i w) w w := by
      have h := hMw.2.1
      rw [← he] at h
      exact h
    obtain ⟨W, hW, hVW, _⟩ := hp.2
    have hs : V(M i w) = {w.val} := by
      cases W with
      | nil => simpa [GraphWalk.support] using hVW
      | cons h W => exact ((List.nodup_cons.mp hW).1 W.end_mem_support).elim
    exact Set.disjoint_left.mp hAY ((mem_singleton_iff.mp (hs ▸ hw)).symm ▸ w.property.1) hvY
  have hfb : f i w ∉ V(A i) := fun h => hwbar
    ((mem_singleton_iff.mp (hMw.2.2.1 ▸
      (show f i w ∈ V(M i w) ∩ V(A i) from ⟨hMw.2.1.right_mem, h⟩))) ▸ hMw.1)
  obtain ⟨a, c, L, Q, ha, hc, hL, hLb, hQ, hQb, hQA, hLQ⟩ := hin i w w.property hwbar
  have haT := hroots i ⟨a, ha, rfl⟩
  have hcT := hroots i ⟨c, hc, rfl⟩
  have hcz : t c ≠ z := fun h => hzT (h ▸ T.bar_subset hcT.2)
  let P := subgraphUnion T.G L (M i w)
  have hmeet : V(L) ∩ V(M i w) = {w.val} :=
    (show V(L) ∩ V(M i w) ⊆ {w.val} from fun _ h =>
      hMw.2.2.1 ▸ ⟨h.2, hL.le.vertexSet_mono h.1⟩).antisymm
        (singleton_subset_iff.mpr ⟨hL.right_mem, hMw.2.1.left_mem⟩)
  have hpv : V(P) = V(L) ∪ V(M i w) := vertexSet_subgraphUnion _ _ _
  have hp : IsBump T P (t a) (f i w) := by
    refine ⟨⟨(hL.mono (hA i)).subgraphUnion hMw.2.1 hmeet, fun h => hfb (h ▸ haT.1),
      haT.2, hMw.1⟩, ?_⟩
    rw [hpv]
    rintro v ⟨h | h, hvT⟩
    · exact Or.inl (hLb ⟨h, hvT⟩)
    · exact Or.inr (hMw.2.2.2.1 ▸ ⟨h, hvT⟩)
  have hpz : z ∉ V(P) := fun h => hzT (hp.1.1.le.vertexSet_mono h)
  obtain ⟨b, hb⟩ := ht.range_t.symm ▸ hΩ.bar_subset hMw.1
  refine ⟨a, b, c, P, Q, contact i w, ha, hc, hb.symm ▸ bump_in_original_society hTG hΩ hp,
    hpz, hcz, hQ, hQb, ?_, hQA.trans sdiff_subset, ⟨v, hpv.symm ▸ Or.inr hw, hvY⟩, ?_⟩
  · rw [hpv, disjoint_union_left]
    refine ⟨hLQ, Set.disjoint_left.mpr fun v hMv hvQ => ?_⟩
    have hvz : v ≠ z := fun h => hzT (h ▸ hMw.2.1.le.vertexSet_mono hMv)
    have hvi := hQA ⟨hvQ, hvz⟩
    have hvw : v = w := mem_singleton_iff.mp (hMw.2.2.1 ▸ ⟨hMv, hvi.1⟩)
    exact hvi.2 (hvw.symm ▸ w.property.2)
  · intro j hji hj
    rw [hpv, disjoint_union_left]
    exact ⟨(hAd hji.symm).mono_left hL.le.vertexSet_mono, hMw.2.2.2.2 j hji hj⟩

/-- The controlled exterior linkage supplies the exact support needed for
packing projected vanes. In the transversal case the original inward
linkage chooses an exit independently of the projected cross. -/
theorem OrderedMinimumBumpRegions.windmill_or_fan_of_projected_caps
    {k r n d : ℕ} (R : OrderedMinimumBumpRegions T k r)
    {Z : Set V} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hr : 17 + 34 * d + 6 * (102 * (34 * d + 101 * (2 * d)) + 1) ≤ r)
    (hAd : Pairwise fun i j => Disjoint V(R.left i) V(R.left j))
    (l u : Fin r → Fin n) (hlud : Pairwise fun i j => Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)))
    (hroots : ∀ i, R.roots i = t '' Icc (l i) (u i))
    (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (hzΩ : z ∉ S.Ω.bar)
    (f : Fin r → V → V) (M : Fin r → V → Graph V E) (contact : Fin r → V → Option (Fin r))
    (hM : ∀ i w, w ∈ V(R.left i) ∩ V(R.right i) → f i w ∈ T.Ω.bar ∧
      IsGraphPathWithEnds T.G (M i w) w (f i w) ∧ V(M i w) ∩ V(R.left i) = {w} ∧
      V(M i w) ∩ T.Ω.bar = {f i w} ∧
      ∀ j, j ≠ i → contact i w ≠ some j → Disjoint V(M i w) V(R.left j))
    (hvane : ∀ i, ∃ (a c b : Fin n) (P Q : Graph V E),
      a < c ∧ c < b ∧ IsBump S P (t a) (t b) ∧ z ∉ V(P) ∧
      IsGraphPathWithEnds S.G Q z (t c) ∧ V(Q) ∩ S.Ω.bar ⊆ {z, t c} ∧
      Disjoint V(P) V(Q) ∧ V(P) ∪ (V(Q) \ {z}) ⊆
        V(R.left i) ∪ ⋃ w : ↥(V(R.left i) ∩ V(R.right i)), V(M i w)) :
    (∃ m : ℕ, 18 ≤ m ∧ ∃ (a c b : Fin m → V) (P Q : Fin m → Graph V E),
      IsWindmill S z a c b P Q) ∨ HasFan S 102 := by
  have hpos : 0 < r := by omega
  have hzZ := (hz ⟨0, hpos⟩).1
  have htz (i : Fin n) : t i ≠ z := fun h => hzΩ (h ▸ ht.range_t ▸ mem_range_self i)
  have hlu (i : Fin r) : l i ≤ u i := by
    obtain ⟨a, ha⟩ := R.roots_nonempty i
    obtain ⟨j, hj, _⟩ := hroots i ▸ ha
    exact hj.1.trans hj.2
  refine windmill_or_fan_of_projected_cap_arms (m := 18) hZ hTG hΩ ht hd ?_
    (fun a c b => a < c ∧ c < b)
    (fun _ _ _ h _ => ⟨OrderEmbedding.ofStrictMono id strictMono_id, h⟩)
    R.left R.right (fun i => (R.separation i).1) hAd l u hlu hlud ?_ hzZ ?_ f M contact hM ?_ ?_
  · simpa only [show (18 : ℕ) - 1 = 17 by decide, show 17 * (2 * d) = 34 * d by omega] using hr
  · intro i a ha
    exact ⟨R.roots_left i (hroots i ▸ ha), R.roots_boundary i (hroots i ▸ ha)⟩
  · intro i v hv
    obtain ⟨a, ha, P, hp, hPA⟩ := R.path_to_left_root i hv
    obtain ⟨j, hj, rfl⟩ := hroots i ▸ ha
    exact ⟨j, hj, P, hp, hPA⟩
  · intro i w hw hwbar
    obtain ⟨c, Q, L, hc, hQ, hQb, hQA, hL, _⟩ := R.spoke_and_interface_linkage i hTG hΩ (hz i)
    obtain ⟨⟨a, ha, hLw⟩, hLQ⟩ := hL w hw
    obtain ⟨_, _, _, hLbar⟩ := path_to_region_interface R i hLw
    obtain ⟨ai, hai, rfl⟩ := hroots i ▸ ha
    obtain ⟨ci, hci, rfl⟩ := hroots i ▸ hc
    refine ⟨ai, ci, L w, Q, hai, hci, hLw.1, ?_, hQ, hQb, hQA, hLQ.symm⟩
    intro v hv
    exact (hLbar hv).resolve_right (fun h => hwbar (h ▸ hv.2))
  · intro i
    obtain ⟨a, c, b, P, Q, hac, hcb, hp, hpz, hQ, hQb, hd, hF⟩ := hvane i
    exact ⟨a, c, b, P, Q, ⟨hac, hcb⟩, hp, hpz, htz c, hQ, hQb, hd, hF⟩

/-- Projected vanes of normalized caps use the actual cyclic order of a
boundary hub and the linear cut for an interior hub. The exit paths use
an inward linkage of the enlarged interface. -/
theorem NormalizedClosedIntervalCaps.windmill_or_fan_of_projected_caps
    {n k r d : ℕ} {Z : Set V} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (R : NormalizedClosedIntervalCaps S T Z t k r)
    (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hr : 18 + 36 * d + 6 * (102 * (36 * d + 101 * (2 * d)) + 1) ≤ r)
    (hz : z ∈ Z)
    (hreach : ∀ i v, v ∈ V(R.left i) \ V(R.right i) → ∃ x ∈ T.Ω.bar,
      Nonempty (GraphWalk ((R.left i).induce (V(R.left i) \ V(R.right i))) v x))
    (C : Fin r → Graph V E) (hC : ∀ i, C i ≤ S.G)
    (hCdel : ∀ i, deleteVertices (C i) {z} = R.left i)
    (hCv : ∀ i, V(C i) = insert z V(R.left i))
    (hin : ∀ i, ∃ P : Fin ((V(R.left i) ∩ V(R.right i)).ncard + 1) → Graph V E,
      Pairwise (fun j j' => Disjoint V(P j) V(P j')) ∧
      ∀ j, IsFromToPath (C i) (P j) (V(R.left i) ∩ T.Ω.bar) (insert z (V(R.left i) ∩ V(R.right i))))
    (f : Fin r → V → V) (M : Fin r → V → Graph V E) (contact : Fin r → V → Option (Fin r))
    (hM : ∀ i w, w ∈ V(R.left i) ∩ V(R.right i) → f i w ∈ T.Ω.bar ∧
      IsGraphPathWithEnds T.G (M i w) w (f i w) ∧ V(M i w) ∩ V(R.left i) = {w} ∧
      V(M i w) ∩ T.Ω.bar = {f i w} ∧
      ∀ j, j ≠ i → contact i w ≠ some j → Disjoint V(M i w) V(R.left j))
    (hvane : ∀ i, ∃ (a c b : Fin n) (P Q : Graph V E),
      ((z ∈ S.Ω.bar ∧ S.Ω.IsClockwiseSeq [z, t a, t c, t b]) ∨
        (z ∉ S.Ω.bar ∧ a < c ∧ c < b)) ∧ IsBump S P (t a) (t b) ∧ z ∉ V(P) ∧ t c ≠ z ∧
      IsGraphPathWithEnds S.G Q z (t c) ∧ V(Q) ∩ S.Ω.bar ⊆ {z, t c} ∧
      Disjoint V(P) V(Q) ∧ V(P) ∪ (V(Q) \ {z}) ⊆
        V(R.left i) ∪ ⋃ w : ↥(V(R.left i) ∩ V(R.right i)), V(M i w)) :
    (∃ m : ℕ, 18 ≤ m ∧ ∃ (a c b : Fin m → V) (P Q : Fin m → Graph V E),
      IsWindmill S z a c b P Q) ∨ HasFan S 102 := by
  classical
  have hzT : z ∉ V(T.G) := fun h => (hTG ▸ h : z ∈ V(deleteVertices S.G Z)).2 hz
  have hroots (i : Fin r) :
      V(R.left i) ∩ T.Ω.bar = t '' Icc (R.lower i) (R.upper i) := by
    have hI : T.Ω.interval (t (R.lower i)) (t (R.upper i)) =
        S.Ω.interval (t (R.lower i)) (t (R.upper i)) := by
      rw [hΩ.interval_eq (R.lower_mem i) (R.upper_mem i), inter_eq_left]
      exact fun v hv => hΩ.1.symm ▸ ⟨hv.1.1, R.complete_interval i hv⟩
    rw [R.left_trace, closedSocietyInterval, hI]
    refine subset_antisymm ?_ ?_
    · rintro v ((rfl | rfl) | hv)
      · exact ⟨_, ⟨le_rfl, (R.corners_ordered i).le⟩, rfl⟩
      · exact ⟨_, ⟨(R.corners_ordered i).le, le_rfl⟩, rfl⟩
      · obtain ⟨j, rfl⟩ := ht.range_t.symm ▸ hv.1.1
        have hj := (mem_interval_iff_indices ht.clockwise_t (R.corners_ordered i)).mp hv
        exact ⟨j, ⟨hj.1.le, hj.2.le⟩, rfl⟩
    · rintro v ⟨j, hj, rfl⟩
      rcases hj.1.lt_or_eq with hl | rfl
      · rcases hj.2.lt_or_eq with hu | rfl
        · exact Or.inr ((mem_interval_iff_indices ht.clockwise_t (R.corners_ordered i)).mpr ⟨hl, hu⟩)
        · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl rfl)
  have hlud : Pairwise fun i j => Disjoint (Icc (R.lower i) (R.upper i))
      (Icc (R.lower j) (R.upper j)) := by
    intro i j h
    refine Set.disjoint_left.mpr fun v hi hj => ?_
    rcases lt_or_gt_of_ne h with h | h
    · exact (not_lt_of_ge (hj.1.trans hi.2)) (R.caps_ordered _ _ h)
    · exact (not_lt_of_ge (hi.1.trans hj.2)) (R.caps_ordered _ _ h)
  have inward (i : Fin r) :
      ∃ (a : V → Fin n) (c : Fin n) (L : V → Graph V E) (Q : Graph V E),
        c ∈ Icc (R.lower i) (R.upper i) ∧ IsGraphPathWithEnds S.G Q z (t c) ∧
        V(Q) ∩ S.Ω.bar ⊆ {z, t c} ∧ V(Q) \ {z} ⊆ V(R.left i) \ V(R.right i) ∧
        ∀ w ∈ V(R.left i) ∩ V(R.right i), a w ∈ Icc (R.lower i) (R.upper i) ∧
          IsGraphPathWithEnds (R.left i) (L w) (t (a w)) w ∧ V(L w) ∩ T.Ω.bar ⊆ {t (a w)} ∧
          Disjoint V(L w) V(Q) := by
    let K := V(R.left i) ∩ V(R.right i)
    let J := insert z K
    have hzK : z ∉ K := fun h => hzT ((R.separation i).1.vertexSet_mono h.1)
    obtain ⟨P, hdP, hp⟩ := hin i
    choose a b hab using hp
    have hinj : Function.Injective b := by
      intro j k he
      by_contra h
      exact Set.disjoint_left.mp (hdP h) (hab j).1.right_mem (he ▸ (hab k).1.right_mem)
    have hfin : K.Finite := T.finite_V.subset (inter_subset_left.trans (R.separation i).1.vertexSet_mono)
    have hb : range b = J := by
      apply eq_of_subset_of_ncard_le (range_subset_iff.mpr fun j => (hab j).right_mem_Y) _ (hfin.insert _)
      rw [ncard_range_of_injective hinj, Nat.card_fin, ncard_insert_of_notMem hzK hfin]
    let idb (v : V) (hv : v ∈ J) := (show v ∈ range b from hb.symm ▸ hv).choose
    have hid (v : V) (hv : v ∈ J) : b (idb v hv) = v :=
      (show v ∈ range b from hb.symm ▸ hv).choose_spec
    have aRoot (j : Fin (K.ncard + 1)) : a j ∈ t '' Icc (R.lower i) (R.upper i) :=
      hroots i ▸ (hab j).left_mem_X
    choose g hg hga using aRoot
    have hzJ : z ∈ J := mem_insert _ _
    let jz := idb z hzJ
    have hz' : b jz = z := hid z hzJ
    let Q := P jz
    have hQ : IsGraphPathWithEnds S.G Q z (t (g jz)) :=
      (hga jz).symm ▸ hz' ▸ ((hab jz).1.mono (hC i)).symm
    have hQloc : V(Q) \ {z} ⊆ V(R.left i) \ V(R.right i) := by
      intro v hv
      have ha := (mem_insert_iff.mp (hCv i ▸ (hab jz).1.le.vertexSet_mono hv.1)).resolve_left hv.2
      refine ⟨ha, fun h => hv.2 ?_⟩
      exact (mem_singleton_iff.mp ((hab jz).2.2 ▸
        ⟨hv.1, mem_insert_of_mem _ ⟨ha, h⟩⟩)).trans hz'
    let j (w : V) := if hw : w ∈ K then idb w (mem_insert_of_mem _ hw) else jz
    refine ⟨g ∘ j, g jz, P ∘ j, Q, hg jz, hQ, ?_, hQloc, ?_⟩
    · rintro v ⟨hv, hvΩ⟩
      by_cases he : v = z
      · exact Or.inl he
      · have hvA := (hQloc ⟨hv, he⟩).1
        have hvT := (R.separation i).1.vertexSet_mono hvA
        have hvb : v ∈ T.Ω.bar := hΩ.1.symm ▸
          ⟨hvΩ, (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hvT).2⟩
        exact Or.inr ((mem_singleton_iff.mp ((hab jz).2.1 ▸ ⟨hv, hvA, hvb⟩)).trans (hga jz).symm)
    · intro w hw
      have hwK : w ∈ K := hw
      have hbj : b (j w) = w := by simpa only [j, dite_eq_left hwK] using hid w (mem_insert_of_mem _ hwK)
      have hdj : j w ≠ jz := fun h => hzK ((hbj.symm.trans ((congrArg b h).trans hz')) ▸ hw)
      have hzP : z ∉ V(P (j w)) := fun hv =>
        Set.disjoint_left.mp (hdP hdj) hv (hz' ▸ (hab jz).1.right_mem)
      have hPA : P (j w) ≤ R.left i :=
        hCdel i ▸ le_deleteVertices (hab (j w)).1.le (disjoint_singleton_right.mpr hzP)
      have hp : IsGraphPathWithEnds (R.left i) (P (j w)) (t (g (j w))) w := by
        rw [hga (j w)]
        exact (congrArg (IsGraphPathWithEnds (R.left i) (P (j w)) (a (j w))) hbj).mp ((hab (j w)).1.of_le hPA)
      refine ⟨hg (j w), hp, ?_, hdP hdj⟩
      rintro v ⟨hv, hvb⟩
      exact (mem_singleton_iff.mp ((hab (j w)).2.1 ▸ ⟨hv, hPA.vertexSet_mono hv, hvb⟩)).trans
        (hga (j w)).symm
  choose a c L Q hc hQ hQb hQA hL using inward
  have pathA (i : Fin r) (v : V) (hv : v ∈ V(R.left i)) :
      ∃ j ∈ Icc (R.lower i) (R.upper i), ∃ P, IsGraphPathWithEnds T.G P v (t j) ∧ V(P) ⊆ V(R.left i) := by
    by_cases hvB : v ∈ V(R.right i)
    · obtain ⟨ha, hp, _, _⟩ := hL i v ⟨hv, hvB⟩
      exact ⟨a i v, ha, L i v, hp.symm.mono (R.separation i).1, hp.le.vertexSet_mono⟩
    · obtain ⟨x, hx, ⟨W⟩⟩ := hreach i v ⟨hv, hvB⟩
      have hs : ((R.left i).induce (V(R.left i) \ V(R.right i))) ≤ R.left i := induce_le sdiff_subset
      have hxA : x ∈ V(R.left i) ∩ T.Ω.bar :=
        ⟨hs.vertexSet_mono (W.mem_vertexSet_of_mem_support W.end_mem_support), hx⟩
      obtain ⟨j, hj, rfl⟩ := (hroots i ▸ hxA : x ∈ t '' Icc (R.lower i) (R.upper i))
      obtain ⟨P, hp, _, _⟩ := exists_isGraphPathWithEnds_of_walk W
      exact ⟨j, hj, P, hp.mono (hs.trans (R.separation i).1), hp.le.vertexSet_mono.trans hs.vertexSet_mono⟩
  let LocalOrder (a c b : Fin n) := (z ∈ S.Ω.bar ∧ S.Ω.IsClockwiseSeq [z, t a, t c, t b]) ∨
    (z ∉ S.Ω.bar ∧ a < c ∧ c < b)
  refine windmill_or_fan_of_projected_cap_arms (m := 19) hZ hTG hΩ ht hd ?_ LocalOrder ?_
    R.left R.right (fun i => (R.separation i).1) R.disjoint_caps R.lower R.upper
    (fun i => (R.corners_ordered i).le) hlud (fun i => (hroots i).symm.subset) hz pathA f M contact hM ?_ hvane
  · simpa only [show (19 : ℕ) - 1 = 18 by decide, show 18 * (2 * d) = 36 * d by omega] using hr
  · intro a c b ho hsep
    by_cases hzΩ : z ∈ S.Ω.bar
    · exact select_linear_vanes_at_boundary_hub ht hzΩ a c b
        (fun i => ((ho i).resolve_right (fun h => h.1 hzΩ)).2) hsep
    · let g : Fin 18 ↪o Fin 19 := OrderEmbedding.ofStrictMono (Fin.castLE (by decide)) (fun _ _ h => h)
      exact ⟨g, fun i => ((ho (g i)).resolve_left (fun h => hzΩ h.1)).2⟩
  · intro i w hw _
    obtain ⟨ha, hp, hpbar, hdis⟩ := hL i w hw
    exact ⟨a i w, c i, L i w, Q i, ha, hc i, hp, hpbar, hQ i, hQb i, hQA i, hdis⟩

/-- A large family of one-gate caps with a common interior attachment
classifies a minimum ordered linked truncation in the original nested society. -/
theorem OrderedMinimumBumpRegions.classification_of_single_gates_in_minimum_linked_truncation
    {U : Society V E} {N : Neighborhood V E} {k r n d s : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (htr : IsPlanarTruncation S U N)
    (hlink : HasOrderedTruncationLinkage S U) (hs : 8 ≤ s) (hn : IsNestedSociety S s)
    (hc : S.IsKConnected 6)
    (hmin : ∀ W I, IsPlanarTruncation U W I → HasOrderedTruncationLinkage U W →
      V(U.G).ncard ≤ V(W.G).ncard)
    {Z : Set V} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (hZ : Z ⊆ V(U.G)) (hTG : T.G = deleteVertices U.G Z)
    (hΩ : U.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : U.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hzΩ : z ∉ U.Ω.bar) (hz : ∀ i, z ∈ regionInteriorAttachments U (R.left i) (R.right i) Z)
    (ha : ∀ i, regionInteriorAttachments U (R.left i) (R.right i) Z ⊆ {z})
    (hK : ∀ i, ∃ w ∉ U.Ω.bar, V(R.left i) ∩ V(R.right i) = {w})
    (hr : 6 * (102 * (34 * d + 101 * (2 * d)) + 1) + Z.ncard + 1 ≤ r) :
    IsNearlyRural S ∨ HasSocietyObstruction S := by
  rcases R.strict_truncation_or_windmill_or_fan_of_single_gates (htr.connected hc) hZ hTG hΩ hnc
      ht hd hzΩ hz ha hK hr with ⟨W, I, ht', hl', hlt⟩ | ⟨_, hm, _, _, _, _, _, hw⟩ | hf
  · exact (not_lt_of_ge (hmin W I ht' hl') hlt).elim
  · exact nearlyRural_or_obstruction_of_windmill_in_linked_truncation hlink htr
      (fun j hj => hc j (by omega)) hw hm
  · obtain ⟨_, _, _, _, _, _, hf⟩ := hlink.lift_fan htr hf
    exact nearlyRural_or_obstruction_of_large_nested_fan hs hn hc hf

end

private theorem inward_linkage_to_minimum_cap_roots
    {A B : Graph V E} {X Y : Set V}
    (hsep : IsGraphSeparation T.G A B) (hX : X ⊆ V(A)) (hY : Y ⊆ V(B))
    (hXbar : X ⊆ T.Ω.bar) (hcover : T.Ω.bar \ X ⊆ V(B))
    (hmin : ∀ G H, IsGraphSeparation T.G G H → X ⊆ V(G) → Y ⊆ V(H) →
      (V(A) ∩ V(B)).ncard ≤ (V(G) ∩ V(H)).ncard) :
    ∃ (f : V → V) (P : V → Graph V E),
      (∀ w ∈ V(A) ∩ V(B), f w ∈ X ∧ P w ≤ A ∧
        IsGraphPathWithEnds T.G (P w) w (f w) ∧ V(P w) ∩ V(B) = {w} ∧
        V(P w) ∩ T.Ω.bar ⊆ {w, f w}) ∧
      (V(A) ∩ V(B)).Pairwise fun w v => Disjoint V(P w) V(P v) := by
  classical
  let Ω := T.Ω.restrict X hXbar
  have hΩ : Ω.bar = X := T.Ω.restrict_bar hXbar
  let U : Society V E := ⟨T.G, Ω, T.finite_V, T.finite_E,
    hΩ.symm ▸ hXbar.trans T.bar_subset⟩
  obtain ⟨f, P, hp, hd⟩ := exterior_linkage_of_minimum_separation (U := U)
    (IsGraphSeparation.symm hsep) hY hX hΩ.symm.subset
    (fun G H hAB hA hB => by
      rw [inter_comm V(B), inter_comm V(G)]
      exact hmin H G (IsGraphSeparation.symm hAB) hB hA)
  have mark {v : V} (hv : v ∈ V(A) ∩ V(B)) :
      v ∈ V(B) ∩ (V(A) ∪ U.Ω.bar) := ⟨hv.2, Or.inl hv.1⟩
  have shorten (w : V) (hw : w ∈ V(A) ∩ V(B)) :
      ∃ a ∈ X, ∃ Q, Q ≤ P w ∧ Q ≤ A ∧ IsGraphPathWithEnds T.G Q w a ∧
        V(Q) ∩ V(B) = {w} ∧ V(Q) ∩ T.Ω.bar ⊆ {w, a} := by
    obtain ⟨a, ha, Q, hQP, hQ, hQa, _⟩ := (hp w (mark hw)).2.1.exists_first_hit
      (show (V(P w) ∩ X).Nonempty from
        ⟨f w, (hp w (mark hw)).2.1.right_mem, hΩ ▸ (hp w (mark hw)).1⟩)
    have hqt := hQ.mono (hp w (mark hw)).2.1.le
    have hQR : V(Q) ∩ V(B) = {w} := Subset.antisymm
      (fun v hv => (hp w (mark hw)).2.2 ▸ ⟨hQP.vertexSet_mono hv.1, hv.2⟩)
      (singleton_subset_iff.mpr ⟨hqt.left_mem, hw.2⟩)
    have hQA : V(Q) ⊆ V(A) := by
      intro v hv
      rcases hsep.2.2.1.symm ▸ hqt.le.vertexSet_mono hv with hv' | hv'
      · exact hv'
      · exact (mem_singleton_iff.mp (hQR ▸ (show v ∈ V(Q) ∩ V(B) from ⟨hv, hv'⟩))).symm ▸ hw.1
    have hQle : Q ≤ A := by
      refine ⟨hQA, fun e u v he => ?_⟩
      have heT := he.mono hqt.le
      have heAB : e ∈ E(A) ∪ E(B) := hsep.2.2.2.1.symm ▸ heT.edge_mem
      rcases heAB with h | h
      · exact (hsep.1.isLink_iff h).mpr heT
      · have heR := (hsep.2.1.isLink_iff h).mpr heT
        have hu : u = w := mem_singleton_iff.mp (hQR ▸ (show u ∈ V(Q) ∩ V(B) from ⟨he.left_mem, heR.left_mem⟩))
        have hv : v = w := mem_singleton_iff.mp (hQR ▸ (show v ∈ V(Q) ∩ V(B) from ⟨he.right_mem, heR.right_mem⟩))
        have h : u = v := hu.trans hv.symm
        have heLoop := he.mono hqt.le
        rw [← h] at heLoop
        exact (hqt.not_isLoopAt he.edge_mem u heLoop).elim
    refine ⟨a, ha.2, Q, hQP, hQle, hqt, hQR, ?_⟩
    rintro v ⟨hv, hvb⟩
    by_cases hr : v ∈ X
    · exact Or.inr (mem_singleton_iff.mp (hQa ▸ (show v ∈ V(Q) ∩ X from ⟨hv, hr⟩)))
    · exact Or.inl (mem_singleton_iff.mp (hQR ▸ (show v ∈ V(Q) ∩ V(B) from ⟨hv, hcover ⟨hvb, hr⟩⟩)))
  let K := V(A) ∩ V(B)
  choose f' hf' Q hQP hQA hQ hQR hQb using fun w : K => shorten w w.property
  let a (w : V) := if hw : w ∈ K then f' ⟨w, hw⟩ else w
  let L (w : V) := if hw : w ∈ K then Q ⟨w, hw⟩ else A
  have eqs (w : V) (hw : w ∈ K) : a w = f' ⟨w, hw⟩ ∧ L w = Q ⟨w, hw⟩ := by simp [a, L, hw]
  refine ⟨a, L, ?_, ?_⟩
  · intro w hw
    rw [(eqs w hw).1, (eqs w hw).2]
    exact ⟨hf' _, hQA _, hQ _, hQR _, hQb _⟩
  · intro w hw v hv hne
    rw [(eqs w hw).2, (eqs v hv).2]
    exact (hd (mark hw) (mark hv) hne).mono (hQP _).vertexSet_mono (hQP _).vertexSet_mono

/-- The whole exterior linkage can be shortened simultaneously. A path
that first reaches a different cap finishes on that cap's inward linkage. -/
private theorem exterior_linkage_with_first_contacts_of_minimum_caps
    {r : ℕ} (A B : Fin r → Graph V E) (X Y : Fin r → Set V)
    (hsep : ∀ i, IsGraphSeparation T.G (A i) (B i))
    (hX : ∀ i, X i ⊆ V(A i)) (hY : ∀ i, Y i ⊆ V(B i))
    (hXbar : ∀ i, X i ⊆ T.Ω.bar) (hYbar : ∀ i, Y i ⊆ T.Ω.bar)
    (hcover : ∀ i, T.Ω.bar \ X i ⊆ V(B i))
    (hmin : ∀ i G H, IsGraphSeparation T.G G H → X i ⊆ V(G) → Y i ⊆ V(H) →
      (V(A i) ∩ V(B i)).ncard ≤ (V(G) ∩ V(H)).ncard)
    (hdis : Pairwise fun i j => Disjoint V(A i) V(A j)) (i : Fin r) :
    ∃ (f : V → V) (P : V → Graph V E) (contact : V → Option (Fin r)),
      (∀ w ∈ V(A i) ∩ (V(B i) ∪ T.Ω.bar), f w ∈ T.Ω.bar ∧
        IsGraphPathWithEnds T.G (P w) w (f w) ∧ V(P w) ∩ V(A i) = {w} ∧
        V(P w) ∩ T.Ω.bar = {f w} ∧
        (∀ j, j ≠ i → contact w ≠ some j → Disjoint V(P w) V(A j))) ∧
      (V(A i) ∩ (V(B i) ∪ T.Ω.bar)).Pairwise
        (fun v w => Disjoint V(P v) V(P w)) := by
  classical
  let I := V(A i) ∩ (V(B i) ∪ T.Ω.bar)
  let J := {j : Fin r // j ≠ i}
  let D := T.Ω.bar ∪ ⋃ j : J, V(A j.val)
  obtain ⟨f, L, hL, hLd⟩ := exterior_linkage_of_minimum_separation (U := T) (hsep i)
    (hX i) (hY i) (hYbar i) (hmin i)
  choose g N hN hNd using fun j =>
    inward_linkage_to_minimum_cap_roots (hsep j) (hX j) (hY j) (hXbar j) (hcover j) (hmin j)
  have otherRight {j : Fin r} (hj : j ≠ i) : V(A i) ⊆ V(B j) := by
    intro w hw
    exact (show w ∈ V(A j) ∪ V(B j) from (hsep j).2.2.1.symm ▸
        (hsep i).1.vertexSet_mono hw).resolve_left (Set.disjoint_left.mp (hdis hj.symm) hw)
  have initial (w : I) : ∃ b ∈ D, ∃ M, M ≤ L w ∧ IsGraphPathWithEnds T.G M w b ∧
      V(M) ∩ V(A i) = {w.val} ∧ V(M) ∩ D = {b} := by
    obtain ⟨b, hb, M, hML, hM, hMD, _⟩ := (hL w w.property).2.1.exists_first_hit
      (show (V(L w) ∩ D).Nonempty from ⟨f w, (hL w w.property).2.1.right_mem,
        Or.inl (hL w w.property).1⟩)
    refine ⟨b, hb.2, M, hML, hM.mono (hL w w.property).2.1.le, ?_, hMD⟩
    exact Subset.antisymm (fun v hv => (hL w w.property).2.2 ▸ ⟨hML.vertexSet_mono hv.1, hv.2⟩)
      (singleton_subset_iff.mpr ⟨hM.left_mem, w.property.1⟩)
  choose b hb M hML hM hMA hMD using initial
  have first (w : I) {v : V} (hv : v ∈ V(M w)) (hvD : v ∈ D) : v = b w :=
    mem_singleton_iff.mp (hMD w ▸ (show v ∈ V(M w) ∩ D from ⟨hv, hvD⟩))
  have cap (w : I) (j : J) {v : V} (hv : v ∈ V(M w)) (hvJ : v ∈ V(A j.val)) :
      v = b w := first w hv (Or.inr (mem_iUnion.mpr ⟨j, hvJ⟩))
  let target (w : I) : Option J :=
    if h : ∃ j : J, b w ∈ V(A j.val) then some h.choose else none
  have targeting (w : I) : ∀ j : J, target w = some j ↔ b w ∈ V(A j.val) := by
    intro j
    by_cases h : ∃ j : J, b w ∈ V(A j.val)
    · rw [show target w = some h.choose from dite_eq_left h, Option.some.injEq]
      refine ⟨fun e => e ▸ h.choose_spec, fun hj => Subtype.ext ?_⟩
      by_contra hn
      exact Set.disjoint_left.mp (hdis hn) h.choose_spec hj
    · rw [show target w = none from dite_eq_right h]
      exact ⟨by simp, fun hj => (h ⟨j, hj⟩).elim⟩
  have gate (w : I) (j : J) (hj : target w = some j) :
      b w ∈ V(A j.val) ∩ V(B j.val) := by
    have hjb := (targeting w j).mp hj
    obtain ⟨v, hv, hvK⟩ := exists_mem_inter_of_isGraphPathWithEnds (hsep j.val)
      (hM w).symm hjb (otherRight j.2 w.property.1)
    exact cap w j hv hvK.1 ▸ hvK
  -- Existing boundary marks finish immediately, including gates on the boundary.
  let patch (w : I) : Option J := if b w ∈ T.Ω.bar then none else target w
  have patch_info (w : I) (j : J) (hj : patch w = some j) :
      b w ∉ T.Ω.bar ∧ target w = some j := by
    by_cases h : b w ∈ T.Ω.bar
    · simp [patch, h] at hj
    · simpa [patch, h] using hj
  have patch_none (w : I) (h : patch w = none) : b w ∈ T.Ω.bar := by
    by_contra hn
    have ht : target w = none := by simpa [patch, hn] using h
    obtain ⟨j, hj⟩ := mem_iUnion.mp ((hb w).resolve_left hn)
    simpa [ht] using (targeting w j).mpr hj
  let p (w : I) : Graph V E := (patch w).elim (M w)
    (fun j => subgraphUnion T.G (M w) (N j.val (b w)))
  let a (w : I) : V := (patch w).elim (b w) (fun j => g j.val (b w))
  have p_none (w : I) (h : patch w = none) : p w = M w ∧ a w = b w := by simp [p, a, h]
  have p_some (w : I) (j : J) (h : patch w = some j) :
      p w = subgraphUnion T.G (M w) (N j.val (b w)) ∧ a w = g j.val (b w) := by simp [p, a, h]
  have hinfo (w : I) : a w ∈ T.Ω.bar ∧ IsGraphPathWithEnds T.G (p w) w (a w) ∧
      V(p w) ∩ V(A i) = {w.val} ∧ V(p w) ∩ T.Ω.bar = {a w} ∧
      ∀ j : J, target w ≠ some j → Disjoint V(p w) V(A j.val) := by
    have hbnd : V(M w) ∩ T.Ω.bar ⊆ {b w} := fun v hv => first w hv.1 (Or.inl hv.2)
    have hcap (j : J) (hne : target w ≠ some j) : Disjoint V(M w) V(A j.val) :=
      Set.disjoint_left.mpr fun v hv hvj => hne ((targeting w j).mpr (cap w j hv hvj ▸ hvj))
    cases hp : patch w with
    | none =>
      rw [(p_none w hp).1, (p_none w hp).2]
      exact ⟨patch_none w hp, hM w, hMA w, hbnd.antisymm (singleton_subset_iff.mpr
        ⟨(hM w).right_mem, patch_none w hp⟩), hcap⟩
    | some j =>
      obtain ⟨hnb, hj⟩ := patch_info w j hp
      have hk := gate w j hj
      obtain ⟨hd, hNA, hnp, _, hnbnd⟩ := hN j.val (b w) hk
      have hmN : V(M w) ∩ V(N j.val (b w)) = {b w} := Subset.antisymm
        (fun v hv => cap w j hv.1 (hNA.vertexSet_mono hv.2))
        (singleton_subset_iff.mpr ⟨(hM w).right_mem, hnp.left_mem⟩)
      have hNbar : V(N j.val (b w)) ∩ T.Ω.bar = {g j.val (b w)} := Subset.antisymm
        (fun v hv => (hnbnd hv).elim (fun e => (hnb (e ▸ hv.2)).elim) id)
        (singleton_subset_iff.mpr ⟨hnp.right_mem, hXbar j.val hd⟩)
      have hMbar : V(M w) ∩ T.Ω.bar = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => hnb (hbnd hv ▸ hv.2)
      rw [(p_some w j hp).1, (p_some w j hp).2]
      refine ⟨hXbar j.val hd, (hM w).subgraphUnion hnp hmN, ?_, ?_, ?_⟩
      · rw [vertexSet_subgraphUnion, union_inter_distrib_right, hMA,
          ((hdis j.2).mono_left hNA.vertexSet_mono).inter_eq, union_empty]
      · rw [vertexSet_subgraphUnion, union_inter_distrib_right, hMbar, hNbar, empty_union]
      · intro l hl
        have hne : j.val ≠ l.val := fun e => hl (hj.trans (congrArg some (Subtype.ext e)))
        rw [vertexSet_subgraphUnion, disjoint_union_left]
        exact ⟨hcap l hl, (hdis hne).mono_left hNA.vertexSet_mono⟩
  have hdM {v w : I} (hne : v ≠ w) : Disjoint V(M v) V(M w) :=
    (hLd v.property w.property (Subtype.coe_injective.ne hne)).mono
      (hML v).vertexSet_mono (hML w).vertexSet_mono
  have hMp {v w : I} (hne : v ≠ w) (j : J) (hj : patch w = some j) :
      Disjoint V(M v) V(N j.val (b w)) := by
    have hk := gate w j (patch_info w j hj).2
    refine Set.disjoint_left.mpr fun x hx hN' => ?_
    have hxv : x = b v := cap v j hx ((hN j.val (b w) hk).2.1.vertexSet_mono hN')
    have hk' := gate v j ((targeting v j).mpr (hxv ▸ (hN j.val (b w) hk).2.1.vertexSet_mono hN'))
    have hxw : x = b w := mem_singleton_iff.mp ((hN j.val (b w) hk).2.2.2.1 ▸ (show x ∈ V(N j.val (b w)) ∩ V(B j.val) from ⟨hN', hxv.symm ▸ hk'.2⟩))
    exact Set.disjoint_left.mp (hdM hne) hx (hxw.symm ▸ (hM w).right_mem)
  have hdP {v w : I} (hne : v ≠ w) : Disjoint V(p v) V(p w) := by
    cases hv : patch v with
    | none =>
      rw [(p_none v hv).1]
      cases hw : patch w with
      | none => rw [(p_none w hw).1]; exact hdM hne
      | some j =>
        rw [(p_some w j hw).1, vertexSet_subgraphUnion, disjoint_union_right]
        exact ⟨hdM hne, hMp hne j hw⟩
    | some j =>
      rw [(p_some v j hv).1, vertexSet_subgraphUnion, disjoint_union_left]
      cases hw : patch w with
      | none => rw [(p_none w hw).1]; exact ⟨hdM hne, (hMp hne.symm j hv).symm⟩
      | some l =>
        rw [(p_some w l hw).1, vertexSet_subgraphUnion, disjoint_union_right, disjoint_union_right]
        have hj := gate v j (patch_info v j hv).2
        have hl := gate w l (patch_info w l hw).2
        refine ⟨⟨hdM hne, hMp hne l hw⟩, ⟨(hMp hne.symm j hv).symm, ?_⟩⟩
        by_cases he : j = l
        · subst l
          have hbne : b v ≠ b w := fun e =>
            Set.disjoint_left.mp (hdM hne) (hM v).right_mem (e.symm ▸ (hM w).right_mem)
          exact hNd j.val hj hl hbne
        · exact (hdis (Subtype.coe_injective.ne he)).mono (hN _ _ hj).2.1.vertexSet_mono
            (hN _ _ hl).2.1.vertexSet_mono
  let f' (w : V) := if hw : w ∈ I then a ⟨w, hw⟩ else w
  let P' (w : V) := if hw : w ∈ I then p ⟨w, hw⟩ else T.G
  let contact (w : V) := if hw : w ∈ I then (target ⟨w, hw⟩).map Subtype.val else none
  refine ⟨f', P', contact, ?_, ?_⟩
  · intro w hw
    change w ∈ I at hw
    simp only [f', P', contact, dite_eq_left hw]
    obtain ⟨ha, hp, hpA, hpB, hc⟩ := hinfo ⟨w, hw⟩
    exact ⟨ha, hp, hpA, hpB, fun j hne hcontact => hc ⟨j, hne⟩
      (fun he => hcontact (by rw [he]; rfl))⟩
  · intro v hv w hw hne
    change v ∈ I at hv
    change w ∈ I at hw
    simp only [P', dite_eq_left hv, dite_eq_left hw]
    exact hdP (fun e => hne (congrArg Subtype.val e))

theorem OrderedMinimumBumpRegions.exterior_linkage_with_first_contacts
    {k r : ℕ} (R : OrderedMinimumBumpRegions T k r)
    (hdis : Pairwise fun i j => Disjoint V(R.left i) V(R.left j)) (i : Fin r) :
    ∃ (f : V → V) (P : V → Graph V E) (contact : V → Option (Fin r)),
      (∀ w ∈ V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar), f w ∈ T.Ω.bar ∧
        IsGraphPathWithEnds T.G (P w) w (f w) ∧ V(P w) ∩ V(R.left i) = {w} ∧
        V(P w) ∩ T.Ω.bar = {f w} ∧
        (∀ j, j ≠ i → contact w ≠ some j → Disjoint V(P w) V(R.left j))) ∧
      (V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar)).Pairwise
        (fun v w => Disjoint V(P v) V(P w)) :=
  exterior_linkage_with_first_contacts_of_minimum_caps R.left R.right R.roots
    (fun j => T.Ω.bar \ R.roots j) R.separation R.roots_left R.complement_right
    R.roots_boundary (fun _ => sdiff_subset) R.complement_right R.minimum hdis i

/-- Simultaneous first-contact arms for disjoint normalized caps. A shared
boundary corner is kept at its own mark. -/
theorem NormalizedClosedIntervalCaps.exterior_linkage_with_first_contacts
    {n k r : ℕ} {Z : Set V} {t : Fin n → V} (R : NormalizedClosedIntervalCaps S T Z t k r) (i : Fin r) :
    ∃ (f : V → V) (P : V → Graph V E) (contact : V → Option (Fin r)),
      (∀ w ∈ V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar), f w ∈ T.Ω.bar ∧
        IsGraphPathWithEnds T.G (P w) w (f w) ∧ V(P w) ∩ V(R.left i) = {w} ∧
        V(P w) ∩ T.Ω.bar = {f w} ∧
        (∀ j, j ≠ i → contact w ≠ some j → Disjoint V(P w) V(R.left j))) ∧
      (V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar)).Pairwise
        (fun v w => Disjoint V(P v) V(P w)) := by
  let X (j : Fin r) := closedSocietyInterval T.Ω (t (R.lower j)) (t (R.upper j))
  let Y (j : Fin r) := closedSocietyInterval T.Ω (t (R.upper j)) (t (R.lower j))
  refine exterior_linkage_with_first_contacts_of_minimum_caps R.left R.right X Y R.separation
    (fun j => (R.left_trace j).symm.subset.trans inter_subset_left)
    (fun j => (R.right_trace j).symm.subset.trans inter_subset_left)
    (fun j => (R.left_trace j).symm.subset.trans inter_subset_right)
    (fun j => (R.right_trace j).symm.subset.trans inter_subset_right) ?_ R.minimum R.disjoint_caps i
  intro j v hv
  have hh : v ∈ X j ∪ Y j :=
    (closed_intervals_cover_bar (R.lower_mem j) (R.upper_mem j) (R.corners_distinct j)).symm ▸ hv.1
  exact ((R.right_trace j).symm.subset (hh.resolve_left hv.2)).1

private theorem OrderedMinimumBumpRegions.augmented_cap_order_of_arms
    {k r : ℕ} (R : OrderedMinimumBumpRegions T k r) (i : Fin r)
    {A₀ U : Society V E} {z : V} {F L G : List V} {f : V → V} {P : V → Graph V E}
    (hTU : T.G ≤ U.G) (hzT : z ∉ V(T.G)) (hUΩ : U.Ω.bar = insert z T.Ω.bar)
    (hUord : U.Ω.IsClockwiseSeq (z :: (F ++ (L ++ G))))
    (hUbar : {v | v ∈ z :: (F ++ (L ++ G))} = U.Ω.bar)
    (hL : {v | v ∈ L} = R.roots i)
    (hKΩ : Disjoint (V(R.left i) ∩ V(R.right i)) T.Ω.bar)
    (hAv : V(A₀.G) = insert z V(R.left i))
    (hAΩ : A₀.Ω.bar = insert z (V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar)))
    (hP : ∀ w ∈ V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar), f w ∈ T.Ω.bar ∧
      IsGraphPathWithEnds T.G (P w) w (f w) ∧ V(P w) ∩ V(R.left i) = {w} ∧
      V(P w) ∩ T.Ω.bar = {f w})
    (hdP : (V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar)).Pairwise fun v w => Disjoint V(P v) V(P w)) :
    ∃ (A : Society V E) (K : List V) (f' : V → V) (P' : V → Graph V E),
      A.G = A₀.G ∧ A.Ω.bar = A₀.Ω.bar ∧ A.Ω.IsClockwiseSeq (L ++ K.reverse) ∧
      {v | v ∈ K} = insert z (V(R.left i) ∩ V(R.right i)) ∧
      (∀ w ∈ A.Ω.bar, f' w ∈ U.Ω.bar ∧ IsGraphPathWithEnds U.G (P' w) w (f' w) ∧
        V(P' w) ∩ V(A.G) = {w} ∧ V(P' w) ∩ U.Ω.bar = {f' w}) ∧
      A.Ω.bar.Pairwise (fun v w => Disjoint V(P' v) V(P' w)) ∧
      (∀ J, (∀ w ∈ J, w ∈ A.Ω.bar) → (A.Ω.IsClockwiseSeq J ↔ U.Ω.IsClockwiseSeq (J.map f'))) ∧
      (∀ w ∈ A.Ω.bar, V(P' w) ⊆ V(A₀.G) ∪ ⋃ v : ↥(V(R.left i) ∩ V(R.right i)), V(P v.val)) := by
  classical
  let J := V(R.left i) ∩ V(R.right i)
  let D := V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar)
  let W := insert z D
  have hW : W = A₀.Ω.bar := hAΩ.symm
  have hzU : z ∈ U.Ω.bar := hUΩ.symm ▸ mem_insert z _
  have hzTbar : z ∉ T.Ω.bar := fun h => hzT (T.bar_subset h)
  have hzD : z ∉ D := fun h => hzT ((R.separation i).1.vertexSet_mono h.1)
  have hDz : D = J ∪ R.roots i := by
    ext v
    constructor
    · rintro ⟨hva, hvb | hvT⟩
      · exact Or.inl ⟨hva, hvb⟩
      · by_contra hn
        exact Set.disjoint_left.mp hKΩ ⟨hva, R.complement_right i ⟨hvT, fun hv => hn (Or.inr hv)⟩⟩ hvT
    · rintro (h | h)
      · exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨R.roots_left i h, Or.inr (R.roots_boundary i h)⟩
  let f' (v : V) := if v = z then z else f v
  let P' (v : V) := if v = z then walkSubgraph (GraphWalk.nil (U.bar_subset hzU)) else P v
  have hs : V(P' z) = {z} := by simp [P', vertexSet_walkSubgraph, GraphWalk.support]
  have hzA : z ∈ V(A₀.G) := hAv.symm ▸ mem_insert z _
  have hinfo (w : V) (hw : w ∈ W) : f' w ∈ U.Ω.bar ∧ IsGraphPathWithEnds U.G (P' w) w (f' w) ∧
      V(P' w) ∩ V(A₀.G) = {w} ∧ V(P' w) ∩ U.Ω.bar = {f' w} := by
    rcases mem_insert_iff.mp hw with rfl | hw'
    · refine ⟨by simpa [f'] using hzU, ?_, ?_, ?_⟩
      · simpa [f', P'] using (isGraphPathWithEnds_walkSubgraph (W := GraphWalk.nil (U.bar_subset hzU))
          (List.nodup_singleton _))
      · rw [hs, inter_eq_left.mpr (singleton_subset_iff.mpr hzA)]
      · rw [hs, show f' w = w by simp [f'], inter_eq_left.mpr (singleton_subset_iff.mpr hzU)]
    · have hne : w ≠ z := fun e => hzD (e ▸ hw')
      have hPz : z ∉ V(P w) := fun h => hzT ((hP w hw').2.1.le.vertexSet_mono h)
      simp only [f', P', ite_eq_right hne]
      refine ⟨hUΩ.symm ▸ mem_insert_of_mem _ (hP w hw').1, (hP w hw').2.1.mono hTU, ?_, ?_⟩
      · rw [hAv, insert_eq, inter_union_distrib_left, (disjoint_singleton_right.mpr hPz).inter_eq,
          empty_union]
        exact (hP w hw').2.2.1
      · rw [hUΩ, insert_eq, inter_union_distrib_left, (disjoint_singleton_right.mpr hPz).inter_eq,
          empty_union]
        exact (hP w hw').2.2.2
  have hpdis : W.Pairwise fun v w => Disjoint V(P' v) V(P' w) := by
    intro v hv w hw hne
    rcases mem_insert_iff.mp hv with rfl | hv'
    · have hw' := (mem_insert_iff.mp hw).resolve_left hne.symm
      rw [hs, disjoint_singleton_left]
      simpa [P', hne.symm] using fun h => hzT ((hP w hw').2.1.le.vertexSet_mono h)
    rcases mem_insert_iff.mp hw with rfl | hw'
    · rw [hs, disjoint_singleton_right]
      simpa [P', hne] using fun h => hzT ((hP v hv').2.1.le.vertexSet_mono h)
    have hvz : v ≠ z := fun e => hzD (e ▸ hv')
    have hwz : w ≠ z := fun e => hzD (e ▸ hw')
    simpa [P', hvz, hwz] using hdP hv' hw' hne
  have hInj : InjOn f' W := by
    intro v hv w hw he
    by_contra hn
    exact Set.disjoint_left.mp (hpdis hv hw hn) (hinfo v hv).2.1.right_mem (he.symm ▸ (hinfo w hw).2.1.right_mem)
  obtain ⟨Ω, hb, ho⟩ := exists_boundary_pullback U.Ω (A₀.finite_V.subset (hW.symm ▸ A₀.bar_subset))
    f' hInj (fun v hv => (hinfo v hv).1)
  let A : Society V E := ⟨A₀.G, Ω, A₀.finite_V, A₀.finite_E, (hb.trans hW) ▸ A₀.bar_subset⟩
  have hEq : A.Ω.bar = W := hb
  have inL : ∀ v ∈ L, v ∈ D := fun v hv => hDz.symm ▸ Or.inr (hL ▸ hv)
  have hFix : ∀ v ∈ L, f' v = v := by
    intro v hv
    have hvD := inL v hv
    have hvT := R.roots_boundary i (hL ▸ (show v ∈ {v | v ∈ L} from hv))
    have hfv : f v = v := (mem_singleton_iff.mp ((hP v hvD).2.2.2 ▸
      (show v ∈ V(P v) ∩ T.Ω.bar from ⟨(hP v hvD).2.1.left_mem, hvT⟩))).symm
    have hne : v ≠ z := fun e => hzD (e ▸ hvD)
    simpa [f', hne] using hfv
  let H := insert z J
  have hHW : H ⊆ W := insert_subset_insert (hDz.symm ▸ subset_union_left)
  let Y := f' '' H
  have hNotL : Disjoint Y {v | v ∈ L} := by
    refine Set.disjoint_left.mpr ?_
    rintro v ⟨w, hw, rfl⟩ hl
    have hv : f' w ∈ W := mem_insert_of_mem _ (inL _ hl)
    have he : w = f' w := hInj (hHW hw) hv (hFix _ hl).symm
    have hwL : w ∈ R.roots i := hL ▸
      (show w ∈ {v | v ∈ L} from he.symm ▸ hl)
    rcases mem_insert_iff.mp hw with e | hw'
    · exact hzTbar (e ▸ R.roots_boundary i hwL)
    · exact Set.disjoint_left.mp hKΩ hw' (R.roots_boundary i hwL)
  let outer := (G ++ [z] ++ F).filter fun v => decide (v ∈ Y)
  have hOuter : {v | v ∈ outer} = Y := by
    ext v
    simp only [outer, mem_ofPred_eq, List.mem_filter, decide_eq_true_eq]
    refine and_iff_right_of_imp ?_
    rintro ⟨w, hw, hwv⟩
    have hvU := hwv ▸ (hinfo w (hHW hw)).1
    have hv := hUbar.symm ▸ hvU
    rcases List.mem_cons.mp hv with e | h
    · simp [e]
    · rcases List.mem_append.mp h with hF | hLG
      · simp [hF]
      · rcases List.mem_append.mp hLG with hL' | hG
        · exact (Set.disjoint_left.mp hNotL ⟨w, hw, hwv⟩ hL').elim
        · simp [hG]
  let inv (v : V) := if hv : v ∈ Y then hv.choose else z
  have hinv {v : V} (hv : v ∈ Y) : inv v ∈ H ∧ f' (inv v) = v := by
    simpa only [inv, dite_eq_left hv] using hv.choose_spec
  let K := (outer.map inv).reverse
  have hKR : K.reverse = outer.map inv := List.reverse_reverse _
  have hK : {v | v ∈ K} = H := by
    ext v
    rw [mem_ofPred_eq, List.mem_reverse, List.mem_map]
    constructor
    · rintro ⟨b, hb', rfl⟩
      exact (hinv (hOuter ▸ hb')).1
    · intro hv
      have hY : f' v ∈ Y := mem_image_of_mem _ hv
      refine ⟨f' v, (show f' v ∈ {v | v ∈ outer} from hOuter.symm ▸ hY), ?_⟩
      exact hInj (hHW (hinv hY).1) (hHW hv) (hinv hY).2
  have horder : A.Ω.IsClockwiseSeq (L ++ K.reverse) := by
    apply (ho _ (fun _ hv => (List.mem_append.mp hv).elim
      (fun h => mem_insert_of_mem _ (inL _ h)) (fun h => hHW (hK ▸ List.mem_reverse.mp h)))).mpr
    have hmapL : L.map f' = L :=
      (List.map_congr_left (g := id) (fun v hv => hFix v hv)).trans (List.map_id _)
    have hmapK : K.reverse.map f' = outer := by
      rw [hKR, List.map_map]
      exact (List.map_congr_left (g := id) (fun b hb' => (hinv (hOuter ▸ hb')).2)).trans (List.map_id _)
    rw [List.map_append, hmapL, hmapK]
    have hrot : U.Ω.IsClockwiseSeq (([z] ++ F) ++ (L ++ G)) := by
      simpa only [List.cons_append, List.nil_append] using hUord
    have hrot' : U.Ω.IsClockwiseSeq (L ++ (G ++ [z] ++ F)) := by
      simpa only [List.append_assoc] using hrot.append_comm
    exact hrot'.sublist ((List.Sublist.refl L).append List.filter_sublist)
  refine ⟨A, K, f', P', rfl, hb.trans hW, horder, hK, ?_, hEq.symm ▸ hpdis, ?_, ?_⟩
  · exact fun v hv => hinfo v (hEq ▸ hv)
  · exact fun ls hl => ho ls fun v hv => hEq ▸ hl v hv
  · intro v hv
    rcases mem_insert_iff.mp (hEq ▸ hv) with rfl | hv'
    · rw [hs]
      exact singleton_subset_iff.mpr (Or.inl hzA)
    have hne : v ≠ z := fun e => hzD (e ▸ hv')
    rcases (hDz ▸ hv' : v ∈ J ∪ R.roots i) with hJ | hr
    · intro x hx
      exact Or.inr (mem_iUnion.mpr ⟨⟨v, hJ⟩, by simpa [P', hne] using hx⟩)
    · have hvT := R.roots_boundary i hr
      have hfv := (mem_singleton_iff.mp ((hP v hv').2.2.2 ▸
        (show v ∈ V(P v) ∩ T.Ω.bar from ⟨(hP v hv').2.1.left_mem, hvT⟩))).symm
      have hpath : IsGraphPathWithEnds T.G (P v) v v := by
        have ht := (hP v hv').2.1
        rw [hfv] at ht
        exact ht
      have hsingle : V(P v) = {v} := by
        obtain ⟨W, hs, hv, _⟩ := hpath.2
        cases W with
        | nil => simpa [GraphWalk.support] using hv
        | cons he W => exact ((List.nodup_cons.mp hs).1 W.end_mem_support).elim
      rw [show P' v = P v by simp [P', hne], hsingle]
      exact singleton_subset_iff.mpr (Or.inl (hAv.symm ▸ mem_insert_of_mem _ (R.roots_left i hr)))

private theorem projected_vane_in_linked_cap_support
    {A U : Society V E} {z : V} {L : List V} {f : V → V} {H : V → Graph V E} {D : Set V}
    (hUord : U.Ω.IsClockwiseSeq (z :: L)) (hUbar : {v | v ∈ z :: L} = U.Ω.bar)
    (hnc : ¬ ∃ P Q, (U.deleteBarVertex z).IsCross P Q)
    (hc : A.IsKConnected 4) (hA : A.G ≤ U.G)
    (hH : ∀ w ∈ A.Ω.bar, f w ∈ U.Ω.bar ∧ IsGraphPathWithEnds U.G (H w) w (f w) ∧
      V(H w) ∩ V(A.G) = {w} ∧ V(H w) ∩ U.Ω.bar = {f w})
    (hd : A.Ω.bar.Pairwise (fun v w => Disjoint V(H v) V(H w)))
    (ho : ∀ J, (∀ w ∈ J, w ∈ A.Ω.bar) →
      (A.Ω.IsClockwiseSeq J ↔ U.Ω.IsClockwiseSeq (J.map f)))
    (hD : V(A.G) ⊆ insert z D) (hHD : ∀ w ∈ A.Ω.bar, V(H w) ⊆ insert z D) :
    A.IsRuralSociety ∨ ∃ (a b c : V) (P Q : Graph V E), IsBump U P a b ∧
      IsGraphPathWithEnds U.G Q z c ∧ V(Q) ∩ U.Ω.bar ⊆ {z, c} ∧
      Disjoint V(P) V(Q) ∧ U.Ω.IsClockwiseSeq [z, a, c, b] ∧
      V(P) ∪ (V(Q) \ {z}) ⊆ D := by
  let K := insert A.G (H '' A.Ω.bar)
  let J := subgraphSUnion U.G K
  have hK : ∀ B ∈ K, B ≤ U.G := by
    rintro B (rfl | ⟨v, hv, rfl⟩)
    · exact hA
    · exact (hH v hv).2.1.le
  have hJ := subgraphSUnion_le hK
  have hAJ : A.G ≤ J := le_subgraphSUnion hK (mem_insert _ _)
  have hHJ (v : V) (hv : v ∈ A.Ω.bar) : H v ≤ J :=
    le_subgraphSUnion hK (mem_insert_of_mem _ (mem_image_of_mem _ hv))
  have hJV : V(J) ⊆ insert z D := by
    rw [show J = subgraphSUnion U.G K from rfl, vertexSet_subgraphSUnion]
    refine iUnion₂_subset fun B hB => ?_
    rcases hB with rfl | ⟨v, hv, rfl⟩
    · exact hD
    · exact hHD v hv
  let F := noEdge U.Ω.bar E
  have hF : F ≤ U.G := noEdge_le_iff.mpr U.bar_subset
  let G := subgraphUnion U.G J F
  have hG : G ≤ U.G := subgraphUnion_le hJ hF
  have hJG : J ≤ G := le_subgraphUnion_left hJ hF
  have hE : E(G) = E(J) := by rw [edgeSet_subgraphUnion hJ hF]; exact union_empty _
  let U' : Society V E := ⟨G, U.Ω, U.finite_V.subset hG.vertexSet_mono,
    U.finite_E.subset hG.edgeSet_mono, subset_union_right⟩
  have hUnc : ¬ ∃ P Q, (U'.deleteBarVertex z).IsCross P Q := by
    rintro ⟨P, Q, h⟩
    obtain ⟨⟨hd, a, b, c, d, hP, hQ, hO⟩, hz⟩ := isCross_deleteBarVertex_iff.mp h
    exact hnc ⟨P, Q, isCross_deleteBarVertex_iff.mpr
      ⟨⟨hd, a, b, c, d, ⟨hP.1.mono hG, hP.2⟩, ⟨hQ.1.mono hG, hQ.2⟩, hO⟩, hz⟩⟩
  have hlink : HasOrderedTruncationLinkage U' A :=
    ⟨f, H, fun v hv => ⟨(hH v hv).1, (hH v hv).2.1.of_le ((hHJ v hv).trans hJG),
      (hH v hv).2.2⟩, hd, ho⟩
  let t : Fin (L.length + 1) → V := Fin.cons z L.get
  have htc : List.ofFn t = z :: L := by
    simp [t, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  have ht : U'.Ω.IsClockwiseSeq (List.ofFn t) := htc.symm ▸ hUord
  have htB : range t = U'.Ω.bar := by
    rw [← show {v | v ∈ List.ofFn t} = range t by ext v; exact List.mem_ofFn, htc]
    exact hUbar
  rcases rural_or_bracketed_spoke_of_linked_cap ht htB hUnc hc (hAJ.trans hJG) hlink with hr | h
  · exact Or.inl hr
  right
  obtain ⟨a, c, b, P, Q, hac, hcb, hP, hQ, hQb, hPQ⟩ := h
  have htinj : Function.Injective t := List.nodup_ofFn.mp ht.1
  have hne : t c ≠ z := fun e =>
    (not_lt_of_ge (Fin.zero_le a)) ((htinj (show t c = t 0 from e)) ▸ hac)
  have hOrd : U.Ω.IsClockwiseSeq [z, t a, t c, t b] := by
    have ha : 0 < a := by
      by_contra! h
      have e : a = 0 := le_antisymm h (Fin.zero_le _)
      have hzP := hP.1.1.left_mem
      rw [e] at hzP
      change z ∈ V(P) at hzP
      exact Set.disjoint_left.mp hPQ hzP hQ.left_mem
    let J : List (Fin (L.length + 1)) := [0, a, c, b]
    have hp : J.Pairwise (· < ·) := by simp [J, ha, hac, hcb, ha.trans hac, ha.trans (hac.trans hcb), hac.trans hcb]
    have hi : StrictMono J.get := fun i j hij => List.pairwise_iff_getElem.mp hp i j i.isLt j.isLt hij
    simpa [← List.map_ofFn, List.ofFn_get, J, t] using clockwise_sublist_of_strictMono ht hi
  have path_support {B : Graph V E} {u v : V} (hp : IsGraphPathWithEnds U'.G B u v) (hne : u ≠ v) :
      V(B) ⊆ V(J) := by
    obtain ⟨W, _, hV, hEdges⟩ := hp.2
    have hnonempty : W.edges ≠ [] := by
      cases W with
      | nil => exact fun _ => hne rfl
      | cons he _ => simp [GraphWalk.edges]
    intro w hw
    obtain ⟨e, he, x, hlink⟩ := W.exists_isLink_of_mem_support hnonempty
      (show w ∈ {v | v ∈ W.support} from hV ▸ hw)
    have he' : e ∈ E(J) := hE ▸ hp.le.edgeSet_mono (hEdges.symm ▸ he)
    exact ((hJ.isLink_iff he').mpr (hlink.mono (hp.le.trans hG))).left_mem
  refine ⟨t a, t b, t c, P, Q, ⟨⟨hP.1.1.mono hG, hP.1.2⟩, hP.2⟩, hQ.mono hG, hQb, hPQ, hOrd, ?_⟩
  rintro v (hv | hv)
  · exact (mem_insert_iff.mp (hJV (path_support hP.1.1 hP.1.2.1 hv))).resolve_left
      (fun he => by
        have hvz : z ∈ V(P) := he ▸ hv
        exact Set.disjoint_left.mp hPQ hvz hQ.left_mem)
  · exact (mem_insert_iff.mp (hJV (path_support hQ hne.symm hv.1))).resolve_left hv.2

/-- An augmented cap with an interior attachment either descends or
projects a cross to a vane supported on the cap and its chosen arms. -/
theorem OrderedMinimumBumpRegions.strict_truncation_or_supported_vane
    {k r : ℕ} (R : OrderedMinimumBumpRegions T k r) (i : Fin r)
    {U : Society V E} {Z : Set V} {z : V} (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G))
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hz : z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (ha : regionInteriorAttachments S (R.left i) (R.right i) Z ⊆ {z})
    (hzΩ : z ∉ S.Ω.bar) (hKΩ : Disjoint (V(R.left i) ∩ V(R.right i)) S.Ω.bar)
    (hUG : U.G = deleteVertices S.G (Z \ {z})) (hUΩ : U.Ω.bar = insert z T.Ω.bar)
    (hUnc : ¬ ∃ P Q, (U.deleteBarVertex z).IsCross P Q)
    {L M F G : List V} (houter : S.Ω.IsClockwiseSeq (L ++ M))
    (houterBar : {v | v ∈ L ++ M} = S.Ω.bar) (hL : {v | v ∈ L} = R.roots i)
    (hUord : U.Ω.IsClockwiseSeq (z :: (F ++ (L ++ G))))
    (hUbar : {v | v ∈ z :: (F ++ (L ++ G))} = U.Ω.bar)
    {f : V → V} {P : V → Graph V E}
    (hP : ∀ w ∈ V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar), f w ∈ T.Ω.bar ∧
      IsGraphPathWithEnds T.G (P w) w (f w) ∧ V(P w) ∩ V(R.left i) = {w} ∧
      V(P w) ∩ T.Ω.bar = {f w})
    (hdP : (V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar)).Pairwise fun v w => Disjoint V(P v) V(P w)) :
    (∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧ V(W.G).ncard < V(S.G).ncard) ∨
    ∃ (a b c : V) (B Q : Graph V E), IsBump S B a b ∧ z ∉ V(B) ∧ c ≠ z ∧
      IsGraphPathWithEnds S.G Q z c ∧ V(Q) ∩ S.Ω.bar ⊆ {z, c} ∧
      Disjoint V(B) V(Q) ∧ U.Ω.IsClockwiseSeq [z, a, c, b] ∧
      V(B) ∪ (V(Q) \ {z}) ⊆ V(R.left i) ∪ ⋃ v : ↥(V(R.left i) ∩ V(R.right i)), V(P v.val) := by
  obtain ⟨A₀, D, hAD, hAv, _, hI, _, hAΩ, hAc, hAu, _, hAG, _, _, _⟩ :=
    R.exists_linked_single_attachment_cap_clean i hc hZ hz.1 hTG hΩ ha hUG hUΩ
  have hTle : T.G ≤ S.G := hTG ▸ deleteVertices_le _ _
  have hUle : U.G ≤ S.G := hUG ▸ deleteVertices_le _ _
  have offZ {v : V} (hv : v ∈ V(T.G)) : v ∉ Z :=
    (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hv).2
  have hzT : z ∉ V(T.G) := fun h => offZ h hz.1
  have hTU : T.G ≤ U.G := by
    rw [hUG]
    refine ⟨fun v hv => ⟨hTle.vertexSet_mono hv, fun h => offZ hv h.1⟩, ?_⟩
    intro e v w he
    exact (deleteVertices_isLink _ _).mpr ⟨he.mono hTle, fun h => offZ he.left_mem h.1,
      fun h => offZ he.right_mem h.1⟩
  obtain ⟨A, K, f', P', hA, hBnd, hO, hK, hP', hdP', ho, hD'⟩ :=
    R.augmented_cap_order_of_arms i hTU hzT hUΩ hUord hUbar hL
      (hKΩ.mono_right hΩ.bar_subset) hAv hAΩ hP hdP
  have hA4 : A.IsKConnected 4 := by
    intro j hj A₁ A₂ hsep
    apply hAc j (by omega) A₁ A₂
    exact ⟨⟨hA ▸ hsep.1.1, hBnd ▸ hsep.1.2⟩, hsep.2.1, hA ▸ hsep.2.2⟩
  let C := V(R.left i) ∪ ⋃ v : ↥(V(R.left i) ∩ V(R.right i)), V(P v.val)
  have hvA : V(A.G) ⊆ insert z C := hA.symm ▸ hAv.symm ▸ insert_subset_insert subset_union_left
  have hpA : ∀ w ∈ A.Ω.bar, V(P' w) ⊆ insert z C := by
    intro w hw v hv
    rcases hD' w hw hv with hv' | hv'
    · exact (mem_insert_iff.mp (hAv ▸ hv')).elim (fun h => Or.inl h)
        (fun h => mem_insert_of_mem _ (Or.inl h))
    · exact mem_insert_of_mem _ (Or.inr hv')
  rcases projected_vane_in_linked_cap_support hUord hUbar hUnc hA4 (hA.symm ▸ hAu)
      hP' hdP' ho hvA hpA with hr | ⟨a, b, c, B, Q, hb, hq, hqb, hd, hc', hsupp⟩
  · left
    obtain ⟨a, Q, Lp, ha, hQ, hQΩ, hQV, hLp, hLL⟩ := R.spoke_and_interface_linkage i hTG hΩ hz
    have hI' : V(A.G) ∩ V(D) = insert z (V(R.left i) ∩ V(R.right i)) := hA.symm ▸ hI
    have hIB : Disjoint (V(A.G) ∩ V(D)) S.Ω.bar := by
      rw [hI', insert_eq, disjoint_union_left]
      exact ⟨disjoint_singleton_left.mpr hzΩ, hKΩ⟩
    have inL (v : V) : v ∈ L ↔ v ∈ R.roots i := by change v ∈ {v | v ∈ L} ↔ _; rw [hL]
    have inK (v : V) : v ∈ K ↔ v ∈ insert z (V(R.left i) ∩ V(R.right i)) := by
      change v ∈ {v | v ∈ K} ↔ _
      rw [hK]
    have hcapBar : {v | v ∈ L ++ K.reverse} = A.Ω.bar := by
      ext v
      rw [hBnd, hAΩ, mem_ofPred_eq, List.mem_append, List.mem_reverse, inL, inK]
      constructor
      · rintro (h | h)
        · exact mem_insert_of_mem _ ⟨R.roots_left i h, Or.inr (R.roots_boundary i h)⟩
        · exact (mem_insert_iff.mp h).elim (fun e => Or.inl e) (fun h => mem_insert_of_mem _ ⟨h.1, Or.inl h.2⟩)
      · rintro (rfl | ⟨hva, hvb | hvT⟩)
        · exact Or.inr (mem_insert _ _)
        · exact Or.inr (mem_insert_of_mem _ ⟨hva, hvb⟩)
        · by_cases hr : v ∈ R.roots i
          · exact Or.inl hr
          · exact (Set.disjoint_left.mp hKΩ ⟨hva, R.complement_right i ⟨hvT, hr⟩⟩ (hΩ.bar_subset hvT)).elim
    exact R.strict_truncation_of_rural_augmented_interface i hTG hΩ hz.1 (hA.symm ▸ hAD)
      (hA.symm ▸ hAv) (hA.symm ▸ hAG) hI' hIB ha hQ hQΩ hQV hLp hLL
      houter houterBar hL (hK.trans hI'.symm) hO hcapBar hr
  · right
    have hbz : z ∉ V(B) := fun h => Set.disjoint_left.mp hd h hq.left_mem
    have hcz : c ≠ z := fun e => (List.nodup_cons.mp hc'.1).1 (by simp [e])
    have toT {v : V} (h : v ∈ U.Ω.bar) (hne : v ≠ z) : v ∈ T.Ω.bar :=
      (mem_insert_iff.mp (hUΩ ▸ h)).resolve_left hne
    have ambient {v : V} (hv : v ∈ V(U.G)) (hb : v ∈ S.Ω.bar) : v ∈ U.Ω.bar := by
      by_cases he : v = z
      · exact hUΩ.symm ▸ Or.inl he
      · exact hUΩ.symm ▸ mem_insert_of_mem _ (hΩ.1.symm ▸ ⟨hb, fun hz => (hUG ▸ hv).2 ⟨hz, he⟩⟩)
    refine ⟨a, b, c, B, Q, ⟨⟨hb.1.1.mono hUle, hb.1.2.1,
      hΩ.bar_subset (toT hb.1.2.2.1 (fun e => hbz (e ▸ hb.1.1.left_mem))),
      hΩ.bar_subset (toT hb.1.2.2.2 (fun e => hbz (e ▸ hb.1.1.right_mem)))⟩,
      fun v hv => hb.2 ⟨hv.1, ambient (hb.1.1.le.vertexSet_mono hv.1) hv.2⟩⟩, hbz, hcz,
      hq.mono hUle, fun v hv => hqb ⟨hv.1, ambient (hq.le.vertexSet_mono hv.1) hv.2⟩, hd, hc', hsupp⟩

/-- Arbitrarily many interface gates are allowed when the caps are
disjoint, their full root blocks are intervals, and neither their gates
nor the common attachment are old boundary marks. -/
theorem OrderedMinimumBumpRegions.strict_truncation_or_windmill_or_fan_of_clean_interior_attachment
    {k r n d : ℕ} (R : OrderedMinimumBumpRegions T k r)
    {Z : Set V} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hr : 17 + 34 * d + 6 * (102 * (34 * d + 101 * (2 * d)) + 1) ≤ r)
    (hdis : Pairwise fun i j => Disjoint V(R.left i) V(R.left j))
    (l u : Fin r → Fin n) (hlu : ∀ i, l i ≤ u i)
    (hld : Pairwise fun i j => Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)))
    (hroots : ∀ i, R.roots i = t '' Icc (l i) (u i))
    (hzΩ : z ∉ S.Ω.bar) (hz : ∀ i, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (ha : ∀ i, regionInteriorAttachments S (R.left i) (R.right i) Z ⊆ {z})
    (hgates : ∀ i, Disjoint (V(R.left i) ∩ V(R.right i)) S.Ω.bar) :
    (∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧ V(W.G).ncard < V(S.G).ncard) ∨
    (∃ m : ℕ, 18 ≤ m ∧ ∃ (a c b : Fin m → V) (P Q : Fin m → Graph V E),
      IsWindmill S z a c b P Q) ∨ HasFan S 102 := by
  classical
  have hrpos : 0 < r := by omega
  have hzZ := (hz ⟨0, hrpos⟩).1
  let filter := fun v : V => decide (v ∈ T.Ω.bar)
  let F := (List.ofFn t).filter filter
  have memF (v : V) : v ∈ F ↔ v ∈ T.Ω.bar := by
    simp only [F, List.mem_filter, filter, decide_eq_true_eq]
    refine and_iff_right_of_imp ?_
    intro hv
    exact List.mem_ofFn.mpr (show v ∈ range t from ht.range_t.symm ▸ hΩ.bar_subset hv)
  have hF : T.Ω.IsClockwiseSeq (List.ofFn F.get) := by
    rw [List.ofFn_get]
    exact hΩ.isClockwiseSeq_iff.mpr ⟨fun v hv => (memF v).mp hv,
      ht.clockwise_t.sublist List.filter_sublist⟩
  have hFb : range F.get = T.Ω.bar := by ext v; exact List.mem_iff_get.symm.trans (memF v)
  obtain ⟨U, hUG, hUΩ, hUcw, _, hUnc⟩ :=
    exists_attachment_society_at_boundary_cut hF hFb hTG hzZ (hZ hzZ) hnc
  have hUenum : U.Ω.IsClockwiseSeq (z :: F) := by
    simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_get] using hUcw
  have hUbar : {v | v ∈ z :: F} = U.Ω.bar := by
    rw [hUΩ]
    ext v
    simpa only [mem_ofPred_eq, List.mem_cons, mem_insert_iff] using or_congr Iff.rfl (memF v)
  obtain ⟨g, hg⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp
    (List.filter_sublist (p := filter) (l := List.ofFn t))
  let j : Fin F.length ↪o Fin n := g.trans (Fin.castOrderIso (List.length_ofFn (f := t))).toOrderEmbedding
  have hj (i : Fin F.length) : t (j i) = F.get i := by
    calc
      t (j i) = (List.ofFn t).get (g i) := by rw [List.get_ofFn]; exact congrArg t (Fin.ext rfl)
      _ = F.get i := (hg i).symm
  have rank {a c b : V} (hord : U.Ω.IsClockwiseSeq [z, a, c, b]) :
      ∃ ai ci bi : Fin n, t ai = a ∧ t ci = c ∧ t bi = b ∧ ai < ci ∧ ci < bi := by
    have inT (v : V) (hv : v ∈ [a, c, b]) : v ∈ T.Ω.bar := by
      have h := hUΩ ▸ hord.2.1 v (List.mem_cons_of_mem _ hv)
      exact (mem_insert_iff.mp h).resolve_left (fun e => (List.nodup_cons.mp hord.1).1 (e ▸ hv))
    obtain ⟨ai, rfl⟩ := hFb.symm ▸ inT a (by simp)
    obtain ⟨ci, rfl⟩ := hFb.symm ▸ inT c (by simp)
    obtain ⟨bi, rfl⟩ := hFb.symm ▸ inT b (by simp)
    have hl : ai.succ < ci.succ := zero_index_clockwise_lt hUcw (hord.sublist (by simp))
    have hr : ci.succ < bi.succ := zero_index_clockwise_lt hUcw (hord.sublist (by simp))
    exact ⟨j ai, j ci, j bi, hj ai, hj ci, hj bi,
      j.strictMono (Fin.succ_lt_succ_iff.mp hl), j.strictMono (Fin.succ_lt_succ_iff.mp hr)⟩
  choose f P contact hP hPd using R.exterior_linkage_with_first_contacts hdis
  by_cases hsmall : ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧ V(W.G).ncard < V(S.G).ncard
  · exact Or.inl hsmall
  right
  refine R.windmill_or_fan_of_projected_caps hZ hTG hΩ ht hd hr hdis l u hld hroots hz hzΩ
    f P contact (fun i w hw => hP i w ⟨hw.1, Or.inl hw.2⟩) ?_
  intro i
  obtain ⟨L, F₁, F₂, hLorder, hLbar, hLset, hwhole⟩ :=
    exists_clockwise_interval_split ht.clockwise_t ht.range_t (hlu i)
  have hLr : {v | v ∈ L} = R.roots i := hLset.trans (hroots i).symm
  have hLfil : L.filter filter = L := List.filter_eq_self.mpr fun v hv =>
    decide_eq_true (R.roots_boundary i (hLr ▸ (show v ∈ {w | w ∈ L} from hv)))
  have hsplit : F = F₁.filter filter ++ (L ++ F₂.filter filter) := by
    change (List.ofFn t).filter filter = _
    rw [← hwhole, List.filter_append, List.filter_append, hLfil]
  obtain ⟨a, b, c, B, Q, hB, hBz, _, hQ, hQb, hBQ, ho, hsupport⟩ :=
    (R.strict_truncation_or_supported_vane i hc hZ hTG hΩ (hz i) (ha i) hzΩ (hgates i)
      hUG hUΩ hUnc hLorder hLbar hLr (hsplit ▸ hUenum) (hsplit ▸ hUbar)
      (fun w hw => ⟨(hP i w hw).1, (hP i w hw).2.1, (hP i w hw).2.2.1, (hP i w hw).2.2.2.1⟩)
      (hPd i)).resolve_left hsmall
  obtain ⟨ai, ci, bi, ea, ec, eb, hac, hcb⟩ := rank ho
  exact ⟨ai, ci, bi, B, Q, hac, hcb, by simpa only [ea, eb] using hB, hBz,
    by simpa only [ec] using hQ, by simpa only [ec] using hQb, hBQ, hsupport⟩

/-- Poor minimum regions classify the linked truncation if the retained
interfaces avoid the old boundary, and boundary attachments occur only
at empty-interface regions. Interior attachments may occur off the
perimeter with arbitrarily many interface gates. -/
theorem OrderedMinimumBumpRegions.classification_of_poor_regions_with_clean_gates
    {U : Society V E} {N : Neighborhood V E} {k r n d s : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (htr : IsPlanarTruncation S U N)
    (hlink : HasOrderedTruncationLinkage S U) (hs : 8 ≤ s) (hn : IsNestedSociety S s)
    (hc : S.IsKConnected 6)
    (hmin : ∀ W I, IsPlanarTruncation U W I → HasOrderedTruncationLinkage U W →
      V(U.G).ncard ≤ V(W.G).ncard ∧ (V(U.G).ncard = V(W.G).ncard → E(U.G).ncard ≤ E(W.G).ncard))
    {Z : Set V} {t : Fin n → V} {X : Fin n → Graph V E}
    (hZ : Z ⊆ V(U.G)) (hTG : T.G = deleteVertices U.G Z) (hΩ : U.Ω.IsRestriction Zᶜ T.Ω)
    (hnc : ¬ ∃ P Q, T.IsCross P Q) (ht : U.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (ha : ∀ i, (regionInteriorAttachments U (R.left i) (R.right i) Z).ncard ≤ 1)
    (hgate : ∀ i, Disjoint (V(R.left i) ∩ V(R.right i)) U.Ω.bar)
    (hboundary : ∀ i z, z ∈ regionInteriorAttachments U (R.left i) (R.right i) Z →
      z ∈ U.Ω.bar → V(R.left i) ∩ V(R.right i) = ∅)
    (hr : let q := 17 + 34 * d + 6 * (102 * (34 * d + 101 * (2 * d)) + 1)
          let p := max (34 * d + Z.ncard + 2) (intersectionSelectionBound k (q + Z.ncard + 1 + 102 * k))
          (Z.ncard + 1) * (p - 1) < r) :
    IsNearlyRural S ∨ HasSocietyObstruction S := by
  let q := 17 + 34 * d + 6 * (102 * (34 * d + 101 * (2 * d)) + 1)
  let p := max (34 * d + Z.ncard + 2) (intersectionSelectionBound k (q + Z.ncard + 1 + 102 * k))
  have hl : 34 * d + Z.ncard + 2 ≤ p := le_max_left _ _
  have hrp : intersectionSelectionBound k (q + Z.ncard + 1 + 102 * k) ≤ p := le_max_right _ _
  have finishFan (h : HasFan U 102) : IsNearlyRural S ∨ HasSocietyObstruction S := by
    obtain ⟨_, _, _, _, _, _, h⟩ := hlink.lift_fan htr h
    exact nearlyRural_or_obstruction_of_large_nested_fan hs hn hc h
  rcases R.select_by_sole_attachment (q := p) hZ ha hr with ⟨e, hno⟩ | ⟨e, z, hattach⟩
  · obtain ⟨W, I, ht', hl', hlt⟩ :=
      (R.select e).strict_truncation_of_unattached_clean_interfaces (htr.connected hc) hZ hTG hΩ hnc
        ht.clockwise_t ht.range_t hno (fun i => hgate (e i)) (by omega)
    exact (not_lt_of_ge (hmin W I ht' hl').1 hlt).elim
  · by_cases hzΩ : z ∈ U.Ω.bar
    · obtain ⟨a, c, b, P, Q, hw⟩ :=
        (R.select e).windmill_of_boundary_attachment_empty_interfaces (htr.connected hc) hmin hZ hTG hΩ hnc
          ht hd hzΩ (fun i => (hattach i).1) (fun i => (hattach i).2)
          (fun i => hboundary (e i) z (hattach i).1 hzΩ) (by omega)
      exact nearlyRural_or_obstruction_of_windmill_in_linked_truncation hlink htr
        (fun j hj => hc j (by omega)) hw le_rfl
    · let R' := R.select e
      rcases R'.fan_or_disjoint_caps_of_common_attachment hTG hΩ (fun i => (hattach i).1) hrp with
        hf | ⟨f, hdis⟩
      · exact finishFan hf
      · let R'' := R'.select f
        obtain ⟨g, l, u, hI, hord⟩ := R''.select_full_boundary_intervals (m := q) hZ hΩ
          ht.clockwise_t ht.range_t le_rfl
        rcases (R''.select g).strict_truncation_or_windmill_or_fan_of_clean_interior_attachment
            (htr.connected hc) hZ hTG hΩ hnc ht hd (show _ ≤ q from le_rfl)
            (fun i j hij => hdis (g.injective.ne hij)) l u (fun i => (hI i).1) hord (fun i => (hI i).2)
            hzΩ (fun i => (hattach (f (g i))).1) (fun i => (hattach (f (g i))).2)
            (fun i => hgate (e (f (g i)))) with
          ⟨W, I, ht', hl', hlt⟩ | ⟨m, hm, a, c, b, P, Q, hw⟩ | hf
        · exact (not_lt_of_ge (hmin W I ht' hl').1 hlt).elim
        · exact nearlyRural_or_obstruction_of_windmill_in_linked_truncation hlink htr
            (fun j hj => hc j (by omega)) hw hm
        · exact finishFan hf

set_option maxHeartbeats 900000 in
/-- A large family of normalized caps with the same sole attachment and
enough strict bumps gives a windmill or a fan in a minimum linked truncation. -/
theorem NormalizedClosedIntervalCaps.windmill_or_fan_of_sole_attachment
    {n k r m d : ℕ} {Z : Set V} {z : V} {t : Fin n → V} {X : Fin n → Graph V E}
    (R : NormalizedClosedIntervalCaps S T Z t k r)
    (hc : S.IsKConnected 6)
    (hmin : ∀ W I, IsPlanarTruncation S W I → HasOrderedTruncationLinkage S W →
      V(S.G).ncard ≤ V(W.G).ncard ∧ (V(S.G).ncard = V(W.G).ncard → E(S.G).ncard ≤ E(W.G).ncard))
    (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hr : 18 + 36 * d + 6 * (102 * (36 * d + 101 * (2 * d)) + 1) ≤ r)
    (hz : z ∈ Z) (ha : ∀ i, regionInteriorAttachments S (R.left i) (R.right i) Z = {z})
    (hpack : ∀ i, HasStrictBumpPacking T (R.left i) (R.right i) m)
    (hm : k + 1 ≤ m) (hm' : k + 3 < 2 * m)
    (hreach : ∀ i v, v ∈ V(R.left i) \ V(R.right i) → ∃ x ∈ T.Ω.bar,
      Nonempty (GraphWalk ((R.left i).induce (V(R.left i) \ V(R.right i))) v x)) :
    (∃ m : ℕ, 18 ≤ m ∧ ∃ (a c b : Fin m → V) (P Q : Fin m → Graph V E), IsWindmill S z a c b P Q) ∨
      HasFan S 102 := by
  classical
  let keep := fun v : V => decide (v ∈ T.Ω.bar)
  let F := (List.ofFn t).filter keep
  have memF (v : V) : v ∈ F ↔ v ∈ T.Ω.bar := by
    simp only [F, keep, List.mem_filter, decide_eq_true_eq]
    exact and_iff_right_of_imp fun hv =>
      List.mem_ofFn.mpr (show v ∈ range t from ht.range_t.symm ▸ hΩ.bar_subset hv)
  have hF : T.Ω.IsClockwiseSeq (List.ofFn F.get) := by
    rw [List.ofFn_get]
    exact hΩ.isClockwiseSeq_iff.mpr ⟨fun v hv => (memF v).mp hv,
      ht.clockwise_t.sublist List.filter_sublist⟩
  have hFb : range F.get = T.Ω.bar := by
    ext v
    exact List.mem_iff_get.symm.trans (memF v)
  obtain ⟨U, hUG, hUΩ, hUnc, hmode⟩ :
      ∃ U : Society V E, U.G = deleteVertices S.G (Z \ {z}) ∧ U.Ω.bar = insert z T.Ω.bar ∧
        (¬ ∃ P Q, (U.deleteBarVertex z).IsCross P Q) ∧
        ((z ∈ S.Ω.bar ∧ S.Ω.IsRestriction (Z \ {z})ᶜ U.Ω) ∨
          (z ∉ S.Ω.bar ∧ U.Ω.IsClockwiseSeq (List.ofFn (Fin.cons z F.get)))) := by
    by_cases hb : z ∈ S.Ω.bar
    · obtain ⟨U, hG, hΩU, hres, hU⟩ := exists_society_restoring_boundary_attachment hTG hΩ hz hb hnc
      exact ⟨U, hG, hΩU, hU, Or.inl ⟨hb, hres⟩⟩
    · obtain ⟨U, hG, hΩU, hEnum, _, hU⟩ := exists_attachment_society_at_boundary_cut hF hFb hTG hz (hZ hz) hnc
      exact ⟨U, hG, hΩU, hU, Or.inr ⟨hb, hEnum⟩⟩
  have hzU : z ∈ U.Ω.bar := hUΩ.symm ▸ mem_insert z _
  have hUle : U.G ≤ S.G := hUG ▸ deleteVertices_le _ _
  have hTle : T.G ≤ S.G := hTG ▸ deleteVertices_le _ _
  have offZ {v : V} (hv : v ∈ V(T.G)) : v ∉ Z :=
    (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hv).2
  have hzT : z ∉ V(T.G) := fun h => offZ h hz
  have hTU : T.G ≤ U.G := by
    rw [hUG]
    refine ⟨fun v hv => ⟨hTle.vertexSet_mono hv, fun h => offZ hv h.1⟩, ?_⟩
    intro e v w he
    exact (deleteVertices_isLink _ _).mpr ⟨he.mono hTle, fun h => offZ he.left_mem h.1,
      fun h => offZ he.right_mem h.1⟩
  have fromT {v : V} (h : v ∈ U.Ω.bar) (hne : v ≠ z) : v ∈ T.Ω.bar :=
    (mem_insert_iff.mp (hUΩ ▸ h)).resolve_left hne
  have fromS {v : V} (hv : v ∈ V(U.G)) (hb : v ∈ S.Ω.bar) : v ∈ U.Ω.bar := by
    by_cases he : v = z
    · exact he.symm ▸ hzU
    · exact hUΩ.symm ▸ mem_insert_of_mem _ (hΩ.1.symm ▸ ⟨hb, fun h => (hUG ▸ hv).2 ⟨h, he⟩⟩)
  obtain ⟨g, hg⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp
    (List.filter_sublist (p := keep) (l := List.ofFn t))
  let j : Fin F.length ↪o Fin n := g.trans (Fin.castOrderIso (List.length_ofFn (f := t))).toOrderEmbedding
  have hj (i : Fin F.length) : t (j i) = F.get i := by
    calc
      t (j i) = (List.ofFn t).get (g i) := by rw [List.get_ofFn]; exact congrArg t (Fin.ext rfl)
      _ = F.get i := (hg i).symm
  obtain ⟨N, s, hs, hsbar, hsz⟩ := clockwise_enum_from hzU
  let F' := List.ofFn fun i : Fin N => s i.succ
  have hSlist : List.ofFn s = z :: F' := by rw [List.ofFn_succ, hsz]
  have hs' : U.Ω.IsClockwiseSeq (z :: F') := hSlist ▸ hs
  have hsbar' : {v | v ∈ z :: F'} = U.Ω.bar := by
    rw [← hsbar, ← hSlist]
    ext v
    exact List.mem_ofFn
  choose f M contact hM hMd using R.exterior_linkage_with_first_contacts
  have hgate (i : Fin r) (w : V) (hw : w ∈ V(R.left i) ∩ V(R.right i)) :=
    hM i w ⟨hw.1, Or.inl hw.2⟩
  have localCaps (i : Fin r) :
      ∃ C : Graph V E, C ≤ S.G ∧ deleteVertices C {z} = R.left i ∧ V(C) = insert z V(R.left i) ∧
        (∃ P : Fin ((V(R.left i) ∩ V(R.right i)).ncard + 1) → Graph V E,
          Pairwise (fun j j' => Disjoint V(P j) V(P j')) ∧
          ∀ j, IsFromToPath C (P j) (V(R.left i) ∩ T.Ω.bar)
            (insert z (V(R.left i) ∩ V(R.right i)))) ∧
        ∃ (a c b : Fin n) (P Q : Graph V E),
          ((z ∈ S.Ω.bar ∧ S.Ω.IsClockwiseSeq [z, t a, t c, t b]) ∨
            (z ∉ S.Ω.bar ∧ a < c ∧ c < b)) ∧ IsBump S P (t a) (t b) ∧
          z ∉ V(P) ∧ t c ≠ z ∧ IsGraphPathWithEnds S.G Q z (t c) ∧
          V(Q) ∩ S.Ω.bar ⊆ {z, t c} ∧ Disjoint V(P) V(Q) ∧
          V(P) ∪ (V(Q) \ {z}) ⊆ V(R.left i) ∪
            ⋃ w : ↥(V(R.left i) ∩ V(R.right i)), V(M i w) := by
    have hX := (R.left_trace i).symm.subset.trans (inter_subset_left :
      V(R.left i) ∩ T.Ω.bar ⊆ V(R.left i))
    have hY := (R.right_trace i).symm.subset.trans (inter_subset_left :
      V(R.right i) ∩ T.Ω.bar ⊆ V(R.right i))
    obtain ⟨C₀, D, hsep, hA, hD, hI, hC₀bar, hC₀conn, hCU, _, hdel⟩ :=
      R.exists_linked_single_attachment_cap i hc hZ hz hTG hΩ (ha i).subset hUG hUΩ
    have hin : ∃ P : Fin ((V(R.left i) ∩ V(R.right i)).ncard + 1) → Graph V E,
        Pairwise (fun j j' => Disjoint V(P j) V(P j')) ∧
        ∀ j, IsFromToPath C₀.G (P j) (V(R.left i) ∩ T.Ω.bar)
          (insert z (V(R.left i) ∩ V(R.right i))) := by
      rcases augmented_cap_linkage_or_unattached_minimum_subcap hTG (R.separation i)
          hX hY hz (R.minimum i) hsep hA hD hI hdel with h | ⟨A', B', hsep', hX', hY', he, hAA, _, hno⟩
      · simpa only [R.left_trace i, hI] using h
      · have hnew : ∀ G H, IsGraphSeparation T.G G H →
            closedSocietyInterval T.Ω (t (R.lower i)) (t (R.upper i)) ⊆ V(G) →
            closedSocietyInterval T.Ω (t (R.upper i)) (t (R.lower i)) ⊆ V(H) →
            (V(A') ∩ V(B')).ncard ≤ (V(G) ∩ V(H)).ncard := by
          rw [he]
          exact R.minimum i
        have hcount : (V(A') ∩ V(B')).ncard + 1 ≤ m := by
          rw [he]
          exact (Nat.add_le_add_right (R.order_le i) 1).trans hm
        obtain ⟨P, a, b, _, hb⟩ := (hpack i).retained_at_cut hsep'
          ((R.left_trace i).subset.trans hX') hcount
        obtain ⟨W, N, htr, hlink, hlt⟩ := R.strict_truncation_of_unattached_minimum_subcap
          i hc hZ hTG hΩ hnc ht.clockwise_t ht.range_t hsep' hAA hX' hY' hnew hno
          (hb 0).1 (hb 0).2.1 (hb 0).2.2
        exact (not_lt_of_ge (hmin W N htr hlink).1 hlt).elim
    let A := V(R.left i) ∪ ⋃ w : ↥(V(R.left i) ∩ V(R.right i)), V(M i w)
    obtain ⟨C, g', P', hC, hCbar, hP', hdP', horder, hsup⟩ :=
      link_augmented_cap_of_exterior_paths hTU hzT hUΩ hCU hA
        (fun w hw => ⟨(hgate i w hw).1, (hgate i w hw).2.1,
          (hgate i w hw).2.2.1, (hgate i w hw).2.2.2.1⟩)
        (fun _ hv _ hw hne => hMd i ⟨hv.1, Or.inl hv.2⟩ ⟨hw.1, Or.inl hw.2⟩ hne)
    have hCconn : C.IsKConnected 4 := by
      intro q hq B₁ B₂ hsep'
      apply hC₀conn q (by omega) B₁ B₂
      exact ⟨⟨hC ▸ hsep'.1.1, (hCbar.trans hC₀bar.symm) ▸ hsep'.1.2⟩,
        hsep'.2.1, hC ▸ hsep'.2.2⟩
    refine ⟨C₀.G, hsep.1, hdel, hA, hin, ?_⟩
    have hVI : T.Ω.interval (t (R.lower i)) (t (R.upper i)) =
        S.Ω.interval (t (R.lower i)) (t (R.upper i)) := by
      rw [hΩ.interval_eq (R.lower_mem i) (R.upper_mem i), inter_eq_left]
      exact fun v hv => hΩ.1.symm ▸ ⟨hv.1.1, R.complete_interval i hv⟩
    have hInterior : (S.Ω.interval (t (R.lower i)) (t (R.upper i))).Nonempty := by
      obtain ⟨hB, hBA, hBB⟩ := R.strict_bump i
      have hvA := hBA.vertexSet_mono hB.1.1.left_mem
      have hvB := Set.disjoint_left.mp hBB hB.1.1.left_mem
      have hv := R.left_trace i ▸ (show R.bump_start i ∈ V(R.left i) ∩ T.Ω.bar from ⟨hvA, hB.1.2.2.1⟩)
      refine ⟨R.bump_start i, hVI ▸ ?_⟩
      rcases hv with (he | he) | hi
      · exact (hvB (he.symm ▸ hY (Or.inl (Or.inr rfl)))).elim
      · exact (hvB (he.symm ▸ hY (Or.inl (Or.inl rfl)))).elim
      · exact hi
    obtain ⟨w, hw⟩ := hInterior
    obtain ⟨p, rfl⟩ := (show w ∈ range t from ht.range_t.symm ▸ hw.1.1)
    have hp := (mem_interval_iff_indices ht.clockwise_t (R.corners_ordered i)).mp hw
    let l : Fin n := ⟨(R.lower i).val + 1, by have := (R.upper i).isLt; omega⟩
    let u : Fin n := ⟨(R.upper i).val - 1, by have := (R.upper i).isLt; omega⟩
    have hlu : l ≤ u := by
      have h₁ := hp.1
      have h₂ := hp.2
      change (R.lower i).val < p.val at h₁
      change p.val < (R.upper i).val at h₂
      change (R.lower i).val + 1 ≤ (R.upper i).val - 1
      omega
    obtain ⟨L, F₁, F₂, hSo, hSb, hL, hwhole⟩ :=
      exists_clockwise_interval_split ht.clockwise_t ht.range_t hlu
    have hL' : {v | v ∈ L} = T.Ω.interval (t (R.lower i)) (t (R.upper i)) := by
      rw [hVI, hL]
      ext v
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact (mem_interval_iff_indices ht.clockwise_t (R.corners_ordered i)).mpr
          ⟨show (R.lower i).val < q.val from hq.1, by
            have huq : q.val ≤ (R.upper i).val - 1 := hq.2
            have := R.corners_ordered i
            change (R.lower i).val < (R.upper i).val at this
            change q.val < (R.upper i).val
            omega⟩
      · intro hv
        obtain ⟨q, rfl⟩ := (show v ∈ range t from ht.range_t.symm ▸ hv.1.1)
        have hq := (mem_interval_iff_indices ht.clockwise_t (R.corners_ordered i)).mp hv
        exact ⟨q, ⟨hq.1, Nat.le_sub_one_of_lt hq.2⟩, rfl⟩
    have hLT (v : V) (hv : v ∈ L) : v ∈ T.Ω.bar :=
      (show v ∈ T.Ω.interval _ _ from hL' ▸ (show v ∈ {w | w ∈ L} from hv)).1.1
    have hblock : ∃ O : List V, U.Ω.IsClockwiseSeq (L ++ O) ∧ {v | v ∈ L ++ O} = U.Ω.bar := by
      rcases hmode with ⟨_, hres⟩ | ⟨_, hcut⟩
      · let O := (F₂ ++ F₁).filter fun v => decide (v ∈ U.Ω.bar)
        have hlv (v : V) (hv : v ∈ L) : v ∈ U.Ω.bar :=
          hUΩ.symm ▸ mem_insert_of_mem _ (hLT v hv)
        refine ⟨O, hres.isClockwiseSeq_iff.mpr ⟨?_, hSo.sublist ((List.Sublist.refl L).append
          List.filter_sublist)⟩, ?_⟩
        · intro v hv
          exact (List.mem_append.mp hv).elim (hlv v)
            (fun hv => by simpa only [O, List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp hv).2)
        · ext v
          change v ∈ L ++ O ↔ v ∈ U.Ω.bar
          simp only [List.mem_append, O, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => h.elim (hlv v) And.right, fun h =>
            (List.mem_append.mp (show v ∈ {w | w ∈ L ++ (F₂ ++ F₁)} from
              hSb.symm ▸ hres.bar_subset h)).imp_right
              (fun hr => ⟨List.mem_append.mp hr, h⟩)⟩
      · have hLf : L.filter keep = L := List.filter_eq_self.mpr fun v hv =>
          decide_eq_true (hLT v hv)
        have hF' : F = F₁.filter keep ++ (L ++ F₂.filter keep) := by
          change (List.ofFn t).filter keep = _
          rw [← hwhole, List.filter_append, List.filter_append, hLf]
        have hcut' : U.Ω.IsClockwiseSeq (z :: F) := by
          simpa only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_get] using hcut
        have hrot : U.Ω.IsClockwiseSeq ((z :: F₁.filter keep) ++ (L ++ F₂.filter keep)) := by
          change U.Ω.IsClockwiseSeq (z :: (F₁.filter keep ++ (L ++ F₂.filter keep)))
          rw [← hF']
          exact hcut'
        refine ⟨F₂.filter keep ++ (z :: F₁.filter keep), ?_, ?_⟩
        · simpa only [List.append_assoc] using hrot.append_comm
        · rw [hUΩ]
          ext v
          have hmem := memF v
          rw [hF'] at hmem
          simp only [mem_ofPred_eq, List.mem_append, List.mem_cons, mem_insert_iff] at hmem ⊢
          tauto
    obtain ⟨O, hUo, hUb⟩ := hblock
    have hnr := R.not_rural_augmentation_of_large_bump_packing i hc hmin hTG hΩ
      (hC.symm ▸ hsep) (hC.symm ▸ hA) hD (hC.symm ▸ hI) hCbar hCconn (hC.symm ▸ hdel)
      ⟨g', P', hP', hdP', horder⟩ hSo hSb hUo hUb hL' (hpack i) hm'
    have hAc : V(C.G) ⊆ insert z A := hC.symm ▸ hA.symm ▸ insert_subset_insert subset_union_left
    obtain ⟨a, b, c, P, Q, hp, hq, hqb, hd, ho, hsupp⟩ :=
      (projected_vane_in_linked_cap_support hs' hsbar' hUnc hCconn (hC.symm ▸ hCU)
        hP' hdP' horder hAc hsup).resolve_left hnr
    have hpz : z ∉ V(P) := fun h => Set.disjoint_left.mp hd h hq.left_mem
    have hne (v : V) (hv : v ∈ [a, c, b]) : v ≠ z := fun he =>
      (List.nodup_cons.mp ho.1).1 (he ▸ hv)
    have hT (v : V) (hv : v ∈ [a, c, b]) : v ∈ T.Ω.bar :=
      fromT (ho.2.1 _ (List.mem_cons_of_mem _ hv)) (hne _ hv)
    obtain ⟨a', rfl⟩ := (show a ∈ range F.get from hFb.symm ▸ hT a (by simp))
    obtain ⟨c', rfl⟩ := (show c ∈ range F.get from hFb.symm ▸ hT c (by simp))
    obtain ⟨b', rfl⟩ := (show b ∈ range F.get from hFb.symm ▸ hT b (by simp))
    refine ⟨j a', j c', j b', P, Q, ?_, ?_, hpz, by simpa only [hj] using hne (F.get c') (by simp),
      by simpa only [hj] using hq.mono hUle, ?_, hd, hsupp⟩
    · rcases hmode with ⟨hb, hres⟩ | ⟨hb, hcut⟩
      · exact Or.inl ⟨hb, by simpa only [hj] using (hres.isClockwiseSeq_iff.mp ho).2⟩
      · refine Or.inr ⟨hb, j.strictMono (Fin.succ_lt_succ_iff.mp ?_),
          j.strictMono (Fin.succ_lt_succ_iff.mp ?_)⟩
        · exact zero_index_clockwise_lt hcut (ho.sublist (by simp))
        · exact zero_index_clockwise_lt hcut (ho.sublist (by simp))
    · rw [hj, hj]
      exact ⟨⟨hp.1.1.mono hUle, hp.1.2.1, hΩ.bar_subset (hT _ (by simp)),
        hΩ.bar_subset (hT _ (by simp))⟩,
        fun v hv => hp.2 ⟨hv.1, fromS (hp.1.1.le.vertexSet_mono hv.1) hv.2⟩⟩
    · rw [hj]
      exact fun v hv => hqb ⟨hv.1, fromS (hq.le.vertexSet_mono hv.1) hv.2⟩
  choose C hC hCdel hCv hin hV using localCaps
  exact R.windmill_or_fan_of_projected_caps hZ hTG hΩ ht hd hr hz hreach
    C hC hCdel hCv hin f M contact hgate hV

end Paper2.ExtKNTW18
