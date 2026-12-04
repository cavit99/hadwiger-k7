module

public import Paper2.ExtKNTW18.OrderedRegionClassification
public import Paper2.ExtKNTW18.PoorRuralTruncations
import Paper2.ExtKNTW18.PoorRuralWindmills
import Paper2.ExtKNTW18.PoorRuralCaps
import Paper2.ExtKNTW18.Depth
import Paper2.ExtKNTW18.IntervalSelection
import Paper2.ExtKNTW18.RuralLift
import Paper2.ExtKNTW18.WindmillPlacement
import Paper2.ExtLinkages.SocietyTruncation
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section2e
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
theorem OrderedMinimumBumpRegions.link_augmented_cap {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) {z : V} {G : Graph V E}
    (hTS : T.G ≤ S.G) (hzT : z ∉ V(T.G)) (hzS : z ∈ S.Ω.bar)
    (hΩ : S.Ω.bar = insert z T.Ω.bar) (hG : G ≤ S.G)
    (hVG : V(G) = insert z V(R.left i)) :
    ∃ (A : Society V E), A.G = G ∧
      A.Ω.bar = insert z (V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar)) ∧
      HasOrderedTruncationLinkage S A := by
  classical
  let D := V(R.left i) ∩ (V(R.right i) ∪ T.Ω.bar)
  let W := insert z D
  have hzD : z ∉ D := fun h => hzT ((R.separation i).1.vertexSet_mono h.1)
  have hWT : W ⊆ V(G) := by
    rw [hVG]
    exact insert_subset_insert inter_subset_left
  obtain ⟨g, L, hL, hd⟩ := exterior_linkage_of_minimum_separation (R.separation i)
    (R.roots_left i) (R.complement_right i) sdiff_subset (R.minimum i)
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
          have hwG' : w ∈ insert z V(R.left i) := hVG ▸ hwG
          have hwA := (mem_insert_iff.mp hwG').resolve_left (fun he => hzP (he ▸ hwP))
          exact (hL v hvD).2.2 ▸ (show w ∈ V(L v) ∩ V(R.left i) from ⟨h.2.1.vertexSet_mono hwP, hwA⟩)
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
  let A : Society V E := ⟨G, Ω, S.finite_V.subset hG.vertexSet_mono,
    S.finite_E.subset hG.edgeSet_mono, hb.symm ▸ hWT⟩
  exact ⟨A, rfl, hb, f, P, fun v hv => info v (hb ▸ hv), hb.symm ▸ hdis,
    fun L hL => ho L (fun v hv => hb ▸ hL v hv)⟩

/-- Put the sole strict attachment into the interface. Every edge
incident with the old strict interior then belongs to the enlarged cap. -/
theorem single_attachment_cap_separation {A B : Graph V E} {Z : Set V} {z : V}
    (hTG : T.G = deleteVertices S.G Z) (hsep : IsGraphSeparation T.G A B)
    (hzZ : z ∈ Z) (hz : z ∈ V(S.G)) (ha : regionInteriorAttachments S A B Z ⊆ {z}) :
    ∃ C D : Graph V E, IsGraphSeparation S.G C D ∧
      V(C) = insert z V(A) ∧ V(D) = V(S.G) \ (V(A) \ V(B)) ∧
      V(C) ∩ V(D) = insert z (V(A) ∩ V(B)) ∧ V(C) \ V(D) = V(A) \ V(B) ∧
      A ≤ C ∧ ∀ e a b, S.G.IsLink e a b → a ∈ V(A) \ V(B) → C.IsLink e a b := by
  let C₀ := S.G.induce (insert z V(A))
  let C := C₀.deleteEdges E(B)
  let D := (deleteVertices S.G (V(A) \ V(B))).deleteEdges E(C)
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
    exact ⟨⟨a, b, hab, mem_insert_of_mem _ has.1, hb⟩, heB⟩
  refine ⟨C, D, ⟨hC, hD, ?_, ?_, disjoint_sdiff_right⟩, hCv, hDv, ?_, ?_, ?_,
    fun e a b he hv => (hC.isLink_iff (inside he hv)).mpr he⟩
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
        mem_insert_of_mem _ he.right_mem⟩, Set.disjoint_left.mp hsep.2.2.2.2 he.edge_mem⟩)).mpr (he.mono hA)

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
  obtain ⟨G, D, hs, hGv, hDv, hi, hstrict, hAG, hlinks⟩ :=
    single_attachment_cap_separation hTG (R.separation i) hz (hZ hz) ha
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
    rcases (mem_insert_iff.mp (show v ∈ insert z V(R.left i) from hGv ▸ hv)) with he | hv'
    · exact hz'.2 he
    · exact (offZ ((R.separation i).1.vertexSet_mono hv')).2 hz'.1)
  have hzT : z ∉ V(T.G) := fun h => (offZ h).2 hz
  have hzU : z ∈ U.Ω.bar := hUΩ.symm ▸ mem_insert z _
  obtain ⟨C, hCG, hCΩ, hl⟩ := R.link_augmented_cap i hTU hzT hzU hUΩ hGU hGv
  refine ⟨C, D, hCG.symm ▸ hs, hCG.symm ▸ hGv, hDv, hCG.symm ▸ hi, hCG.symm ▸ hstrict,
    hCΩ, ?_, hCG.symm ▸ hGU, hl, hCG.symm ▸ hAG, hCG.symm ▸ hlinks⟩
  refine region_connected_of_few_attachments (B := D) (Z := ∅) (a := 0) hc (empty_subset _) (by omega) ?_ ?_ ?_
  · have he : deleteVertices S.G ∅ = S.G := (deleteVertices_le _ _).antisymm
      ⟨fun _ h => ⟨h, by simp⟩, fun _ _ _ h =>
        (deleteVertices_isLink _ _).mpr ⟨h, by simp, by simp⟩⟩
    rw [he, hCG]
    exact hs
  · rintro v ⟨hvC, hvD | hvΩ⟩
    · have hv : v ∈ insert z (V(R.left i) ∩ V(R.right i)) := hi ▸
        (show v ∈ V(G) ∩ V(D) from ⟨hCG ▸ hvC, hvD⟩)
      rw [hCΩ]
      rcases mem_insert_iff.mp hv with he | ⟨hA, hB⟩
      · exact mem_insert_iff.mpr (Or.inl he)
      · exact mem_insert_of_mem _ ⟨hA, Or.inl hB⟩
    · have hv : v ∈ insert z V(R.left i) := hGv ▸ (hCG ▸ hvC)
      rcases mem_insert_iff.mp hv with he | hvA
      · exact hCΩ.symm ▸ mem_insert_iff.mpr (Or.inl he)
      · have hvT := (R.separation i).1.vertexSet_mono hvA
        exact hCΩ.symm ▸ mem_insert_of_mem _ ⟨hvA, Or.inr (hΩ.1.symm ▸ ⟨hvΩ, (offZ hvT).2⟩)⟩
  · simp [regionInteriorAttachments]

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
  obtain ⟨C, D, hCD, hCv, hDv, hI, hstrict, hCΩ, hcC, hCU, hlink, _, _⟩ :=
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
    rw [hva, hvb] at hp
    rw [hvc] at hq hqb
    refine ⟨ia, ic, ib, P, Q, ?_, ?_,
      ⟨⟨hp.1.1.mono hCD.1, hp.1.2.1, hfoot ia, hfoot ib⟩,
        fun w hw => hp.2 ⟨hw.1, hbar ⟨hp.1.1.le.vertexSet_mono hw.1, hw.2⟩⟩⟩,
      hPz, hq.mono hCD.1, fun he => hzΩ (he ▸ hfoot ic),
      fun w hw => hqb ⟨hw.1, hbar ⟨hq.le.vertexSet_mono hw.1, hw.2⟩⟩, hd, ?_⟩
    · exact Fin.succ_lt_succ_iff.mp (hsa.symm ▸ hsc.symm ▸ hac)
    · exact Fin.succ_lt_succ_iff.mp (hsc.symm ▸ hsb.symm ▸ hcb)
    · rintro w ⟨hw, hwz⟩
      have hwC : w ∈ V(C.G) := hw.elim (fun h => hp.1.1.le.vertexSet_mono h) (fun h => hq.le.vertexSet_mono h)
      have hwA := (mem_insert_iff.mp (show w ∈ insert z V(R.left i) from hCv ▸ hwC)).resolve_left hwz
      exact ⟨hwA, Set.disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr hi) hwA⟩
  · left
    have hLZ : C.Ω.IsClockwiseSeq (L ++ [z]) := (show C.Ω.IsClockwiseSeq ([z] ++ L) from hclock).append_comm
    have hLZbar : {v | v ∈ L ++ [z]} = C.Ω.bar := by
      rw [hb]
      ext w
      simp [or_comm]
    exact R.strict_truncation_of_rural_augmented_empty_interface i hTG hΩ hz hzΩ hi hCD
      (rural_of_no_cross (fun j hj => hcC j (by omega)) hcross) hDv
      (by simpa [hi] using hI) hstrict houter houterBar hL hLZ hLZbar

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

/-- At a bag index, at most one cap owns the boundary interval there.
Every other cap whose support spans the index meets one of its two bag
separators. Disjoint caps therefore admit a large subfamily with separated
full bag supports. -/
theorem OrderedMinimumBumpRegions.select_separated_left_supports {k r n d m : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (hG : T.G ≤ S.G)
    {t : Fin n → V} {X : Fin n → Graph V E} (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (hdis : Pairwise fun i j => Disjoint V(R.left i) V(R.left j))
    (l u : Fin r → Fin n) (hroots : ∀ i, R.roots i = t '' Icc (l i) (u i))
    (hcount : (m - 1) * (2 * d + 1) < r) :
    ∃ e : Fin m → Fin r, Function.Injective e ∧ ∀ i j, i < j → ∀ a b : Fin n,
      (V(R.left (e i)) ∩ V(X a)).Nonempty → (V(R.left (e j)) ∩ V(X b)).Nonempty → a < b := by
  classical
  have hleft (i : Fin r) : R.left i ≤ S.G := (R.separation i).1.trans hG
  have spans (i : Fin r) := exists_support_span ht (hleft i).vertexSet_mono
    ((R.roots_nonempty i).mono (R.roots_left i))
  choose lo hi hle hlo hhi hbnd using spans
  rcases interval_packing_or_transversal m (fun i => (lo i).val) (fun i => (hi i).val) hle with
    ⟨e, he⟩ | ⟨J, hJ, hhit⟩
  · refine ⟨e, ?_, fun i j hij a b ha hb => ?_⟩
    · intro i j hij
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact (not_lt_of_ge (hle (e i))) (hij ▸ he i j h)
      · exact (not_lt_of_ge (hle (e j))) (hij.symm ▸ he j i h)
    · exact (hbnd _ _ ha).2.trans_lt ((show hi (e i) < lo (e j) from he _ _ hij).trans_le
        (hbnd _ _ hb).1)
  · have cut (p : ℕ) := exists_bag_separation_at_linear_gap ht hd p
    choose A B hsep hA hB hsize using cut
    let C (p : ℕ) := (V(A p) ∩ V(B p)) ∪ (V(A (p + 1)) ∩ V(B (p + 1)))
    let I (p : ℕ) := (Finset.univ : Finset (Fin r)).filter fun i => (lo i).val ≤ p ∧ p ≤ (hi i).val
    have hCfin (p : ℕ) : (C p).Finite := by
      apply S.finite_V.subset
      exact union_subset (inter_subset_left.trans (hsep p).1.vertexSet_mono)
        (inter_subset_left.trans (hsep (p + 1)).1.vertexSet_mono)
    have hit_cut (i : Fin r) {p : ℕ} {a b : V} {P : Graph V E}
        (hp : IsGraphPathWithEnds S.G P a b) (hP : V(P) ⊆ V(R.left i))
        (ha : a ∈ V(A p)) (hb : b ∈ V(B p)) :
        ∃ v ∈ V(R.left i), v ∈ V(A p) ∩ V(B p) := by
      obtain ⟨v, hv, hv'⟩ := exists_mem_inter_of_isGraphPathWithEnds (hsep p) hp ha hb
      exact ⟨v, hP hv, hv'⟩
    have pick (p : ℕ) (i : I p) : ∃ a : Option V,
        (∃ v ∈ V(R.left i.val), v ∈ C p ∧ a = some v) ∨
          (a = none ∧ (l i.val).val ≤ p ∧ p ≤ (u i.val).val) := by
      obtain ⟨hp₀, hp₁⟩ := (Finset.mem_filter.mp i.property).2
      by_cases hu : (u i.val).val < p
      · obtain ⟨v, hv, hvX⟩ := hhi i.val
        obtain ⟨a, ha, P, hp, hpA⟩ := R.path_to_left_root i.val hv
        obtain ⟨j, hj, rfl⟩ := hroots i.val ▸ ha
        obtain ⟨w, hw, hc⟩ := hit_cut i.val (hp.mono hG).symm hpA
          ((hA p j ((show j.val ≤ (u i.val).val from hj.2).trans_lt hu)).vertexSet_mono (ht.mem_vertexSet j))
          ((hB p _ hp₁).vertexSet_mono hvX)
        exact ⟨some w, Or.inl ⟨w, hw, Or.inl hc, rfl⟩⟩
      · by_cases hl : p < (l i.val).val
        · obtain ⟨v, hv, hvX⟩ := hlo i.val
          obtain ⟨a, ha, P, hp, hpA⟩ := R.path_to_left_root i.val hv
          obtain ⟨j, hj, rfl⟩ := hroots i.val ▸ ha
          obtain ⟨w, hw, hc⟩ := hit_cut i.val (p := p + 1) (hp.mono hG) hpA
            ((hA (p + 1) _ (by omega)).vertexSet_mono hvX)
            ((hB (p + 1) j (Nat.succ_le_of_lt (hl.trans_le hj.1))).vertexSet_mono (ht.mem_vertexSet j))
          exact ⟨some w, Or.inl ⟨w, hw, Or.inr hc, rfl⟩⟩
        · exact ⟨none, Or.inr ⟨rfl, le_of_not_gt hl, le_of_not_gt hu⟩⟩
    have count (p : ℕ) : (I p).card ≤ 2 * d + 1 := by
      choose f hf using pick p
      let Y := insert none (Option.some '' C p)
      have hfY (i : I p) : f i ∈ Y := by
        rcases hf i with ⟨v, _, hv, he⟩ | ⟨he, _, _⟩
        · exact Or.inr (he.symm ▸ mem_image_of_mem _ hv)
        · exact Or.inl he
      have hfin : Y.Finite := ((hCfin p).image Option.some).insert none
      have hinj : Function.Injective f := by
        intro i j he
        by_contra hne
        have hij : i.val ≠ j.val := fun h => hne (Subtype.ext h)
        have hj := hf j
        rw [← he] at hj
        rcases hf i with ⟨v, hv, _, hv'⟩ | ⟨hi, hi₀, hi₁⟩ <;>
          rcases hj with ⟨w, hw, _, hw'⟩ | ⟨hj, hj₀, hj₁⟩
        · exact Set.disjoint_left.mp (hdis hij) hv ((Option.some.inj (hv'.symm.trans hw')) ▸ hw)
        · simpa using hj.symm.trans hv'
        · simpa using hi.symm.trans hw'
        · let a : Fin n := ⟨p, hi₁.trans_lt (u i.val).isLt⟩
          have ha (k : I p) (h₀ : (l k.val).val ≤ p) (h₁ : p ≤ (u k.val).val) :
              t a ∈ R.roots k.val := by
            rw [hroots]
            exact ⟨a, ⟨h₀, h₁⟩, rfl⟩
          exact Set.disjoint_left.mp (R.disjoint_roots hij) (ha i hi₀ hi₁) (ha j hj₀ hj₁)
      have h := ncard_le_ncard (range_subset_iff.mpr hfY) hfin
      rw [ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe] at h
      have hC : (C p).ncard ≤ 2 * d := (ncard_union_le _ _).trans
        (by simpa only [two_mul] using Nat.add_le_add (hsize p) (hsize (p + 1)))
      refine h.trans ((ncard_insert_le _ _).trans ?_)
      rw [ncard_image_of_injective _ (Option.some_injective V)]
      exact Nat.add_le_add_right hC 1
    have h := Finset.card_le_card (show (Finset.univ : Finset (Fin r)) ⊆ J.biUnion I from fun i _ => by
      obtain ⟨p, hp, hlow, hhigh⟩ := hhit i
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow, hhigh⟩⟩)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact (not_lt_of_ge (h.trans ((Finset.card_biUnion_le_card_mul _ _ _ fun p _ => count p).trans
      (Nat.mul_le_mul_right _ (by omega))))) hcount |>.elim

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

/-- An exit through a specified longitude can stop on the first other
cap it meets and finish inside that cap. For disjoint caps this leaves
at most one other cap to exclude when choosing the spokes. -/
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
  classical
  let Y := T.Ω.bar \ R.roots i
  let U : Society V E := ⟨T.G, T.Ω.restrict Y sdiff_subset, T.finite_V, T.finite_E,
    (T.Ω.restrict_bar sdiff_subset).symm ▸ sdiff_subset.trans T.bar_subset⟩
  have hU : U.Ω.bar = Y := T.Ω.restrict_bar sdiff_subset
  let D := Y ∪ ⋃ j : {j // j ∈ J ∧ j ≠ i}, V(R.left j.val)
  obtain ⟨f, L, hL, _⟩ := exterior_linkage_of_minimum_separation (U := U) (R.separation i)
    (R.roots_left i) (R.complement_right i) hU.symm.subset (R.minimum i)
  have hwK := hP.right_mem_Y
  have hLw := hL w ⟨hwK.1, Or.inl hwK.2⟩
  obtain ⟨b, hb, M, hML, hM, hMD, _⟩ := hLw.2.1.exists_first_hit
    (show (V(L w) ∩ D).Nonempty from ⟨f w, hLw.2.1.right_mem, Or.inl (hU ▸ hLw.1)⟩)
  have hMT := hM.mono hLw.2.1.le
  obtain ⟨hPT, ha, _, hPbar⟩ := path_to_region_interface R i hP
  have meet : V(P) ∩ V(M) = {w} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hPT.right_mem, hMT.left_mem⟩)
    rintro v ⟨hvP, hvM⟩
    exact hLw.2.2 ▸ ⟨hML.vertexSet_mono hvM, hP.1.le.vertexSet_mono hvP⟩
  let C := subgraphUnion T.G P M
  have hC := hPT.subgraphUnion hMT meet
  have hCv : V(C) = V(P) ∪ V(M) := vertexSet_subgraphUnion _ _ _
  have hCleft : V(C) ∩ V(R.left i) = V(P) := by
    rw [hCv, union_inter_distrib_right, inter_eq_left.mpr hP.1.le.vertexSet_mono]
    refine union_eq_left.mpr fun v hv => ?_
    have h : v = w := mem_singleton_iff.mp (hLw.2.2 ▸ ⟨hML.vertexSet_mono hv.1, hv.2⟩)
    exact h.symm ▸ hPT.right_mem
  have first {v : V} (hv : v ∈ V(M)) (hvD : v ∈ D) : v = b :=
    mem_singleton_iff.mp (hMD ▸ ⟨hv, hvD⟩)
  have cb : V(C) ∩ T.Ω.bar ⊆ {a, b} := by
    rw [hCv]
    rintro v ⟨hvP | hvM, hv⟩
    · exact (hPbar ⟨hvP, hv⟩).elim Or.inl (fun he => (hw (he ▸ hv)).elim)
    · by_cases hh : v ∈ R.roots i
      · have he : v = w := mem_singleton_iff.mp
          (hLw.2.2 ▸ ⟨hML.vertexSet_mono hvM, R.roots_left i hh⟩)
        exact (hw (he ▸ hv)).elim
      · exact Or.inr (first hvM (Or.inl ⟨hv, hh⟩))
  have cap {j : Fin r} (hj : j ∈ J) (hne : j ≠ i) :
      V(C) ∩ V(R.left j) ⊆ {b} := by
    rw [hCv]
    rintro v ⟨hvP | hvM, hv⟩
    · exact (Set.disjoint_left.mp (hJ hi hj hne.symm) (hP.1.le.vertexSet_mono hvP) hv).elim
    · exact first hvM (Or.inr (mem_iUnion.mpr ⟨⟨j, hj, hne⟩, hv⟩))
  by_cases hbY : b ∈ Y
  · refine ⟨b, hbY.2, C, ⟨⟨hC, fun he => hbY.2 (he ▸ ha), R.roots_boundary i ha, hbY.1⟩, cb⟩,
      hCleft, ?_⟩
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
  have hmeet : V(C) ∩ V(F) = {b} :=
    subset_antisymm (fun v hv => cap j.2.1 j.2.2 ⟨hv.1, hF.vertexSet_mono hv.2⟩)
      (singleton_subset_iff.mpr ⟨hC.right_mem, hFpath.left_mem⟩)
  have hdout : d ∉ R.roots i := fun h => Set.disjoint_left.mp (R.disjoint_roots j.2.2) hd h
  have hnb : b ∉ T.Ω.bar := fun h =>
    hbY ⟨h, fun hbroot => Set.disjoint_left.mp (hJ hi j.2.1 j.2.2.symm) (R.roots_left i hbroot) hjb⟩
  let Q := subgraphUnion T.G C F
  have hQv : V(Q) = V(C) ∪ V(F) := vertexSet_subgraphUnion _ _ _
  have hFd : Disjoint V(F) V(R.left i) := (hJ j.2.1 hi j.2.2).mono_left hF.vertexSet_mono
  refine ⟨d, hdout, Q, ⟨⟨hC.subgraphUnion hFpath hmeet, fun h => hdout (h ▸ ha),
    R.roots_boundary i ha, R.roots_boundary j.val hd⟩, ?_⟩,
    ?_, {j.val}, by simp, ?_⟩
  · rw [hQv]
    rintro v ⟨hvC | hvF, hv⟩
    · exact (cb ⟨hvC, hv⟩).elim Or.inl (fun h => (hnb (h ▸ hv)).elim)
    · exact (hFbar ⟨hvF, hv⟩).elim (fun h => (hnb (h ▸ hv)).elim) Or.inr
  · rw [hQv, union_inter_distrib_right, hCleft, hFd.inter_eq, union_empty]
  · intro l hl hli hlj
    have hne : l ≠ j.val := by simpa using hlj
    rw [hQv, disjoint_union_left]
    refine ⟨Set.disjoint_left.mpr fun v hvC hvL => ?_,
      (hJ j.2.1 hl hne.symm).mono_left hF.vertexSet_mono⟩
    have he := mem_singleton_iff.mp (cap hl hli ⟨hvC, hvL⟩)
    exact Set.disjoint_left.mp (hJ j.2.1 hl hne.symm) hjb (he ▸ hvL)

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
  classical
  obtain ⟨e, l, u, hI, hId⟩ := R.select_full_boundary_intervals hZ hΩ ht.clockwise_t ht.range_t hr
  unfold HasTwoSidedLongitude at hdata
  choose a w L c Q hL hw hla har hQ using hdata
  have exits (i : Fin (3 * q)) := R.exiting_bump_with_first_contact (Set.univ : Set (Fin r))
    (fun _ _ _ _ h => hRdis h) (fun j _ w hw => hlink j w hw) (Set.mem_univ (e i))
    (hL (e i)) (hw (e i))
  choose b hb P hP hPA K hK havoid using exits
  let f (i : Fin (3 * q)) := if h : ∃ j, e j ∈ K i then h.choose else i
  have hf {i j : Fin (3 * q)} (hj : e j ∈ K i) : f i = j := by
    have h : ∃ k, e k ∈ K i := ⟨j, hj⟩
    rw [show f i = h.choose from dite_eq_left h]
    exact e.injective (Finset.card_le_one.mp (hK i) _ h.choose_spec _ hj)
  obtain ⟨I, _, hcard, hsel⟩ := exists_subfamily_avoiding_contacts f Finset.univ
  have hIq : q ≤ I.card := by
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.mul_le_mul_left_iff (by decide : 0 < 3)] using hcard
  have a_in (i : Fin (3 * q)) : a (e i) ∈ Icc (l i) (u i) := by
    obtain ⟨j, hj, he⟩ := (hI i).2 ▸ (hL (e i)).left_mem_X
    exact ht.injective_t he ▸ hj
  have c_in (i : Fin (3 * q)) (ε : Bool) : c (e i) ε ∈ Icc (l i) (u i) := by
    obtain ⟨j, hj, he⟩ := (hI i).2 ▸ (hQ (e i) ε).1
    exact ht.injective_t he ▸ hj
  have ha_inj : Function.Injective (a ∘ e) := by
    intro i j he
    by_contra h
    change a (e i) = a (e j) at he
    exact Set.disjoint_left.mp (hId h) (a_in i) (he.symm ▸ a_in j)
  let J := I.image (a ∘ e)
  have hJq : q ≤ J.card := by
    rwa [Finset.card_image_of_injective _ ha_inj]
  let rank := J.orderEmbOfCardLe hJq
  have pick (i : Fin q) : ∃ j ∈ I, a (e j) = rank i :=
    Finset.mem_image.mp (J.orderEmbOfCardLe_mem hJq i)
  choose g hg hga using pick
  have hginj : Function.Injective g := fun i j he => rank.injective
    ((hga i).symm.trans ((congrArg (a ∘ e) he).trans (hga j)))
  have before {i j : Fin q} (hij : i < j) : u (g i) < l (g j) := by
    have hlt := rank.strictMono hij
    rw [← hga i, ← hga j] at hlt
    have hdij := Set.disjoint_left.mp (hId (hginj.ne hij.ne))
    by_contra! h
    rcases le_total (l (g i)) (l (g j)) with h' | h'
    · exact hdij ⟨h', h⟩ ⟨le_rfl, (hI _).1⟩
    · exact hdij ⟨le_rfl, (hI _).1⟩ ⟨h', (a_in _).1.trans (hlt.le.trans (a_in _).2)⟩
  have hbs (i : Fin (3 * q)) : b i ∈ S.Ω.bar := hΩ.bar_subset (hP i).1.2.2.2
  have exists_end (i : Fin (3 * q)) : ∃ j, t j = b i :=
    (show b i ∈ range t from ht.range_t.symm ▸ hbs i)
  choose j hj using exists_end
  have exit (i : Fin (3 * q)) : j i < c (e i) false ∨ c (e i) true < j i := by
    have hout : j i ∉ Icc (l i) (u i) := fun h => hb i ((hI i).2.symm ▸ ⟨_, h, hj i⟩)
    by_cases h : j i < l i
    · exact Or.inl (h.trans_le (c_in i false).1)
    · exact Or.inr ((c_in i true).2.trans_lt (lt_of_not_ge fun h' => hout ⟨le_of_not_gt h, h'⟩))
  have clean (i j : Fin q) (ε : Bool) : Disjoint V(P (g i)) V(Q (e (g j)) ε) := by
    refine Set.disjoint_left.mpr fun v hvP hvQ => ?_
    have hvz : v ≠ z := fun he =>
      (show v ∉ Z from (hTG ▸ (hP (g i)).1.1.le.vertexSet_mono hvP :
        v ∈ V(deleteVertices S.G Z)).2) (he.symm ▸ hz)
    have hvA := (hQ (e (g j)) ε).2.2.2.2.1 ⟨hvQ, hvz⟩
    by_cases h : i = j
    · subst j
      exact Set.disjoint_left.mp (hQ (e (g i)) ε).2.2.2.2.2 (hPA (g i) ▸ ⟨hvP, hvA⟩) hvQ
    · have hnot : e (g j) ∉ K (g i) :=
        fun hh => hsel _ (hg i) _ (hg j) (hginj.ne h) (hf hh)
      exact Set.disjoint_left.mp (havoid (g i) _ (Set.mem_univ _)
        (e.injective.ne (hginj.ne (Ne.symm h))) hnot) hvP hvA
  exact windmill_or_fan_of_two_sided_exits ht hd hq
    (fun i => a (e (g i))) (j ∘ g) (fun ε i => c (e (g i)) ε) (P ∘ g) (fun ε i => Q (e (g i)) ε)
    (hZ hz) (fun i => ⟨hla _, har _⟩)
    (fun i j hij => (c_in (g i) true).2.trans_lt ((before hij).trans_le (a_in (g j)).1))
    (fun i => exit (g i)) (fun i => hj (g i) ▸ bump_in_original_society hTG hΩ (hP (g i)))
    (fun ε i => ⟨(hQ _ ε).2.1, (hQ _ ε).2.2.1, (hQ _ ε).2.2.2.1⟩)
    (fun ε i j => clean i j ε)
    (fun i j h ε δ => (hRdis (e.injective.ne (hginj.ne h))).mono
      (hQ _ ε).2.2.2.2.1 (hQ _ δ).2.2.2.2.1)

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

end Paper2.ExtKNTW18
