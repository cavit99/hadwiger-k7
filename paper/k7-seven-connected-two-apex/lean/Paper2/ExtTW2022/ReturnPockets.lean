module

public import GraphMinor.GM09.Lawns
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section11b
import GraphMinor.GM09.NestUncrossing
import Paper2.ExtTW2022.ReturnGeometry

/-! A path blocking a ring shortcut in an exterior pocket produces a
nested return. The pocket arguments come from
`Paper2.ExtLinkages.ExcursionBlocking` at revision `1c321dc`. -/

@[expose] public section

namespace Paper2.ExtTW2022

open Graph Set GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface
open Topology

/-- In a clean presentation, a path with just its ends on the inner
boundary determines an ear. -/
theorem exists_ear_of_return {V E : Type} {N : Neighborhood V E}
    {D : Presentation N} (hclean : IsCleanPresentation D)
    {P : Graph V E} {a b : V} (hP : IsGraphPathWithEnds N.G P a b) (hab : a ≠ b)
    (ha : a ∈ N.Ω₀.bar) (hb : b ∈ N.Ω₀.bar)
    (hd : Disjoint (V(P) \ {a, b}) N.Ω₀.bar) :
    ∃ L A B, EarData D.Δ₀ (graphDrawingSubgraphU D.Γ P) L A B
      (vertexPt D.Γ a) (vertexPt D.Γ b) := by
  obtain ⟨hline, hne⟩ := isLineWithEnds_graphDrawingSubgraphU D.Γ hP hab
  rw [vertexEquiv_eq_vertexPt, vertexEquiv_eq_vertexPt] at hline hne
  refine exists_earData hclean.disc₀ hline hne (hclean.vertexPt_mem_discBd ha)
    (hclean.vertexPt_mem_discBd hb) ?_
  rintro x ⟨hx, hΔ⟩
  obtain ⟨v, hv, rfl⟩ := hclean.exists_bar_of_mem (subgraphU_subset_U D.Γ hP.le hx) hΔ
  have hvP := mem_vertexSet_of_vertexPt_mem D.Γ hP.le (N.bar₀_subset hv) hx
  by_contra hn
  have h : v ∉ ({a, b} : Set V) := by
    rintro (rfl | rfl)
    · exact hn (Or.inl rfl)
    · exact hn (Or.inr rfl)
  exact disjoint_left.mp hd ⟨hvP, h⟩ hv

/-- A path blocking an excursion can have ends anywhere outside its
open pocket. It can share inner boundary vertices with the excursion. -/
theorem exists_nested_return_of_path_outside_pocket {V E : Type} {S S₀ : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition S₀ N) {D : Presentation N}
    (hclean : IsCleanPresentation D) {P R : Graph V E} (hP : P ≤ N.G)
    {L A B : Set EuclideanPlane} {u v : EuclideanPlane}
    (ear : EarData D.Δ₀ (graphDrawingSubgraphU D.Γ P) L A B u v)
    {a b q : V} (hR : IsGraphPathWithEnds S.G R a b)
    (ha : a ∈ V(N.G) → vertexPt D.Γ a ∉ interior L)
    (hb : b ∈ V(N.G) → vertexPt D.Γ b ∉ interior L)
    (hd : V(P) ∩ V(R) ⊆ N.Ω₀.bar) (he : Disjoint E(P) E(R))
    (hqR : q ∈ V(R)) (hqN : q ∈ V(N.G)) (hqL : vertexPt D.Γ q ∈ interior L) :
    ∃ (Q : Graph V E) (x y : V), Q ≤ R ∧ q ∈ V(Q) ∧
      IsGraphPathWithEnds N.G Q x y ∧ x ≠ y ∧
      x ∈ N.Ω₀.bar ∧ y ∈ N.Ω₀.bar ∧ Disjoint (V(Q) \ {x, y}) N.Ω₀.bar ∧
      ∃ L' A' B', EarData D.Δ₀ (graphDrawingSubgraphU D.Γ Q) L' A' B'
        (vertexPt D.Γ x) (vertexPt D.Γ y) ∧ L' ⊆ L ∧ L' \ D.Δ₀ ⊆ interior L := by
  classical
  have hq₀ : q ∉ N.Ω₀.bar := fun h =>
    disjoint_left.mp ear.disjoint_interior hqL (Surface.discBd_subset _
      (hclean.vertexPt_mem_discBd h))
  have hV₀ : N.Ω₀.bar = V(S₀.G) ∩ V(N.G) := hcomp.2.2.1 ▸ hcomp.2.2.2
  have hqCore : q ∉ V(S₀.G) := fun h => hq₀ (hV₀.symm ▸ ⟨h, hqN⟩)
  have hSep := hcomp.1.1
  have hprefix {T : Graph V E} {t : V} (hTR : T ≤ R)
      (hT : IsGraphPathWithEnds S.G T q t) (ht : t ∈ V(N.G) → vertexPt D.Γ t ∉ interior L) :
      ∃ W ≤ T, ∃ x ∈ N.Ω₀.bar, IsGraphPathWithEnds N.G W q x ∧
        Disjoint (V(W) \ {x}) N.Ω₀.bar := by
    have hhit : (V(T) ∩ N.Ω₀.bar).Nonempty := by
      by_contra hn
      have hsepT : Disjoint (V(T) \ {q, t}) (V(S₀.G) ∩ V(N.G)) := by
        rw [← hV₀]
        exact disjoint_left.mpr fun x hx hx₀ => hn ⟨x, hx.1, hx₀⟩
      have hTN := (le_or_le_of_isGraphPathWithEnds hSep hT hsepT).resolve_left
        (fun h => hqCore (h.vertexSet_mono hT.left_mem))
      have hvt : Disjoint V(T) V(P) := Set.disjoint_left.mpr fun z hz hzP =>
        hn ⟨z, hz, hd ⟨hzP, hTR.vertexSet_mono hz⟩⟩
      have hdP : Disjoint (graphDrawingSubgraphU D.Γ T) (graphDrawingSubgraphU D.Γ P) :=
        disjoint_subgraphU_of_disjoint_vertexSet D.Γ hTN hP hvt
      have hdL : Disjoint (graphDrawingSubgraphU D.Γ T) (discBd L) := by
        rw [ear.bdL, disjoint_left]
        rintro x hx (hxA | hxP)
        · have hx₀ := Surface.discBd_subset D.Δ₀ (ear.A_subset hxA)
          obtain ⟨z, hz, rfl⟩ := hclean.exists_bar_of_mem (subgraphU_subset_U D.Γ hTN hx) hx₀
          exact hn ⟨z, mem_vertexSet_of_vertexPt_mem D.Γ hTN (N.bar₀_subset hz) hx, hz⟩
        · exact disjoint_left.mp hdP hx hxP
      have hconn := isPreconnected_graphDrawingSubgraphU D.Γ (hT.of_le hTN)
      rcases subset_interior_or_compl ear.disc hconn hdL with hin | hout
      · exact ht (hTN.vertexSet_mono hT.right_mem)
          (hin (vertexPt_mem_subgraphU D.Γ hT.right_mem hTN))
      · exact hout (vertexPt_mem_subgraphU D.Γ hT.left_mem hTN) (interior_subset hqL)
    obtain ⟨x, hx, W, _, hW, _, hWp, _, _, _, _, hWd⟩ := hT.exists_first_split_at_mem hhit
    have hd' : Disjoint (V(W) \ {q, x}) (V(S₀.G) ∩ V(N.G)) := by
      rw [← hV₀]
      exact hWd.mono_left (sdiff_subset_sdiff_right (singleton_subset_iff.mpr
        (mem_insert_of_mem _ (mem_singleton _))))
    have hWS := hWp.mono hT.le
    have hWN := (le_or_le_of_isGraphPathWithEnds hSep hWS hd').resolve_left
      (fun h => hqCore (h.vertexSet_mono hWp.left_mem))
    exact ⟨W, hW, x, hx.2, hWS.of_le hWN, hWd⟩
  obtain ⟨R₁, R₂, h₁, h₂, h₁p, h₂p, _, h₁₂, _⟩ := hR.exists_split_at hqR
  obtain ⟨U, hU, x, hx, hUp, hUd⟩ := hprefix h₁ (h₁p.symm.mono hR.le) ha
  obtain ⟨W, hW, y, hy, hWp, hWd⟩ := hprefix h₂ (h₂p.mono hR.le) hb
  have hUW : V(U) ∩ V(W) = {q} := subset_antisymm
    ((inter_subset_inter hU.vertexSet_mono hW.vertexSet_mono).trans h₁₂.subset)
    (singleton_subset_iff.mpr ⟨hUp.left_mem, hWp.left_mem⟩)
  have hxy : x ≠ y := by
    rintro rfl
    have h : x ∈ V(U) ∩ V(W) := ⟨hUp.right_mem, hWp.right_mem⟩
    rw [hUW, mem_singleton_iff] at h
    exact hq₀ (h ▸ hx)
  let Q := subgraphUnion N.G U W
  have hQ : IsGraphPathWithEnds N.G Q x y := hUp.symm.subgraphUnion hWp hUW
  have hQR : Q ≤ R := by
    apply (Compatible.of_le_le (hQ.le.trans hSep.2.1) hR.le).le_iff.mpr
    change V(subgraphUnion N.G U W) ⊆ V(R) ∧ E(subgraphUnion N.G U W) ⊆ E(R)
    rw [vertexSet_subgraphUnion, edgeSet_subgraphUnion hUp.le hWp.le]
    exact ⟨union_subset (hU.trans h₁).vertexSet_mono (hW.trans h₂).vertexSet_mono,
      union_subset (hU.trans h₁).edgeSet_mono (hW.trans h₂).edgeSet_mono⟩
  have hqQ : q ∈ V(Q) := (le_subgraphUnion_left hUp.le hWp.le).vertexSet_mono hUp.left_mem
  have hQd : Disjoint (V(Q) \ {x, y}) N.Ω₀.bar := by
    rw [disjoint_left]
    rintro z ⟨hz, hn⟩ hz₀
    change z ∈ V(subgraphUnion N.G U W) at hz
    rw [vertexSet_subgraphUnion] at hz
    rcases hz with hz | hz
    · exact disjoint_left.mp hUd ⟨hz, fun h => hn (Or.inl h)⟩ hz₀
    · exact disjoint_left.mp hWd ⟨hz, fun h => hn (Or.inr h)⟩ hz₀
  obtain ⟨L', A', B', ear'⟩ := exists_ear_of_return hclean hQ hxy hx hy hQd
  have hdd : Disjoint (graphDrawingSubgraphU D.Γ P \ D.Δ₀) (graphDrawingSubgraphU D.Γ Q \ D.Δ₀) := by
    refine disjoint_left.mpr (fun z hzP hzQ => ?_)
    have hi : z ∈ graphDrawingSubgraphU D.Γ P ∩ graphDrawingSubgraphU D.Γ Q := ⟨hzP.1, hzQ.1⟩
    rw [graphDrawingSubgraphU_inter_of_disjoint_edgeSet D.Γ hP hQ.le
      (he.mono_right hQR.edgeSet_mono)] at hi
    obtain ⟨a, ha, hz⟩ := mem_iUnion₂.mp hi
    have ha₀ := hd ⟨ha.1, hQR.vertexSet_mono ha.2⟩
    rw [vertexSet_eq_vertexPt D.Γ (N.bar₀_subset ha₀), mem_singleton_iff] at hz
    exact hzP.2 (hz.symm ▸ Surface.discBd_subset _ (hclean.vertexPt_mem_discBd ha₀))
  have hqo : vertexPt D.Γ q ∈
      graphDrawingSubgraphU D.Γ Q \ {vertexPt D.Γ x, vertexPt D.Γ y} := by
    refine ⟨vertexPt_mem_subgraphU D.Γ hqQ hQ.le, ?_⟩
    rintro (h | h)
    · exact hq₀ (vertexPt_injOn D.Γ hqN (N.bar₀_subset hx) h ▸ hx)
    · exact hq₀ (vertexPt_injOn D.Γ hqN (N.bar₀_subset hy) h ▸ hy)
  have hOpen := hdd.mono
    (fun _ hz => ⟨hz.1, disjoint_left.mp ear.disjoint_open hz⟩)
    (fun _ hz => ⟨hz.1, disjoint_left.mp ear'.disjoint_open hz⟩)
  have hsub := (ear.open_subset_or ear' hOpen).resolve_right
    (fun h => h hqo (Or.inr (interior_subset hqL)))
  have hLL := ear.subset_of_open_subset ear' hsub
  refine ⟨Q, x, y, hQR, hqQ, hQ, hxy, hx, hy, hQd, L', A', B', ear', hLL, ?_⟩
  rintro z ⟨hz, hz₀⟩
  rw [interior_eq_discInt_plane ear.disc]
  refine ⟨hLL hz, fun hzbd => ?_⟩
  have hzbd' : z ∈ discBd L' := by
    by_contra hn
    have hzint : z ∈ interior L' := by
      rw [interior_eq_discInt_plane ear'.disc]
      exact ⟨hz, hn⟩
    have hzin := interior_mono hLL hzint
    rw [interior_eq_discInt_plane ear.disc] at hzin
    exact hzin.2 hzbd
  rw [ear.bdL] at hzbd
  rw [ear'.bdL] at hzbd'
  exact disjoint_left.mp hdd
    ⟨hzbd.resolve_left fun h => hz₀ (Surface.discBd_subset _ (ear.A_subset h)), hz₀⟩
    ⟨hzbd'.resolve_left fun h => hz₀ (Surface.discBd_subset _ (ear'.A_subset h)), hz₀⟩

/-- A second path with both ends on the outer rim and a vertex in an
excursion pocket contains a return to the inner rim inside that pocket,
provided it misses the original excursion. -/
theorem exists_nested_return_of_blocker {V E : Type} {S S₀ : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition S₀ N) {D : Presentation N}
    (hclean : IsCleanPresentation D) {P R : Graph V E} (hP : P ≤ N.G)
    {L A B : Set EuclideanPlane} {u v : EuclideanPlane}
    (ear : EarData D.Δ₀ (graphDrawingSubgraphU D.Γ P) L A B u v)
    (hL : L ⊆ D.Δ) {a b q : V} (hR : IsGraphPathWithEnds S.G R a b)
    (ha : a ∈ N.Ω.bar) (hb : b ∈ N.Ω.bar) (hd : Disjoint V(P) V(R))
    (hqR : q ∈ V(R)) (hqN : q ∈ V(N.G)) (hqL : vertexPt D.Γ q ∈ interior L) :
    ∃ (Q : Graph V E) (x y : V), Q ≤ R ∧ q ∈ V(Q) ∧
      IsGraphPathWithEnds N.G Q x y ∧ x ≠ y ∧
      x ∈ N.Ω₀.bar ∧ y ∈ N.Ω₀.bar ∧ Disjoint (V(Q) \ {x, y}) N.Ω₀.bar ∧
      ∃ L' A' B', EarData D.Δ₀ (graphDrawingSubgraphU D.Γ Q) L' A' B'
        (vertexPt D.Γ x) (vertexPt D.Γ y) ∧ L' ⊆ L ∧ L' \ D.Δ₀ ⊆ interior L := by
  have hout {t : V} (ht : t ∈ N.Ω.bar) (_ : t ∈ V(N.G)) : vertexPt D.Γ t ∉ interior L := by
    have hbd : vertexPt D.Γ t ∈ subBd D.Δ :=
      (D.mem_bd_Δ_iff t (N.bar_subset ht)).mpr ht
        ((mem_vertexSet_iff D.Γ (N.bar_subset ht)).mpr rfl)
    rw [GraphMinor.GM11.subBd_eq_frontier] at hbd
    exact fun h => hbd.2 (interior_mono hL h)
  have he : Disjoint E(P) E(R) := by
    refine disjoint_left.mpr (fun e heP heR => ?_)
    obtain ⟨x, y, hl⟩ := P.exists_isLink_of_mem_edgeSet heP
    have hr := hR.le.isLink_iff'.mpr ⟨hl.mono (hP.trans hcomp.1.1.2.1), heR⟩
    exact disjoint_left.mp hd hl.left_mem hr.left_mem
  exact exists_nested_return_of_path_outside_pocket hcomp hclean hP ear hR
    (hout ha) (hout hb) (fun _ hz => (disjoint_left.mp hd hz.1 hz.2).elim) he hqR hqN hqL

/-- In a minimum linkage, a return extending beyond a ring strictly
inside the annulus produces another return meeting that ring. Its open
pocket lies inside the first pocket, which permits iteration. -/
theorem exists_linkage_with_nested_returns {V E : Type} {S S₀ : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition S₀ N)
    {D : Presentation N} (hclean : IsCleanPresentation D)
    {s r : ℕ} {C : Fin s → Graph V E} (hC : N.IsNest D C)
    (a b : Fin r → V) (ha : ∀ i, a i ∈ N.Ω.bar) (hb : ∀ i, b i ∈ N.Ω.bar)
    (hex : ∃ F : Fin r → Graph V E,
      (∀ i, IsGraphPathWithEnds S.G (F i) (a i) (b i)) ∧
      Pairwise (fun i j => Disjoint V(F i) V(F j))) :
    ∃ F : Fin r → Graph V E,
      (∀ i, IsGraphPathWithEnds S.G (F i) (a i) (b i)) ∧
      Pairwise (fun i j => Disjoint V(F i) V(F j)) ∧
      (∀ Q : Fin r → Graph V E, (∀ i, IsGraphPathWithEnds S.G (Q i) (a i) (b i)) →
        Pairwise (fun i j => Disjoint V(Q i) V(Q j)) → totalUnionEdges C F ≤ totalUnionEdges C Q) ∧
      ∀ (i : Fin r) (j : Fin s) {K L A B : Set EuclideanPlane}
        {P : Graph V E} {x y w : V} (_hP : IsGraphPathWithEnds N.G P x y),
        P ≤ F i → w ∈ V(P) → vertexPt D.Γ w ∉ K →
        IsClosedDisc K → discBd K = graphDrawingSubgraphU D.Γ (C j) →
        D.Δ₀ ⊆ interior K → Disjoint V(C j) N.Ω.bar → L ⊆ D.Δ →
        EarData D.Δ₀ (graphDrawingSubgraphU D.Γ P) L A B (vertexPt D.Γ x) (vertexPt D.Γ y) →
        ∃ k ≠ i, ∃ (Q : Graph V E) (x' y' : V), Q ≤ F k ∧ (V(Q) ∩ V(C j)).Nonempty ∧
          IsGraphPathWithEnds N.G Q x' y' ∧ x' ≠ y' ∧
          x' ∈ N.Ω₀.bar ∧ y' ∈ N.Ω₀.bar ∧ Disjoint (V(Q) \ {x', y'}) N.Ω₀.bar ∧
          ∃ L' A' B', EarData D.Δ₀ (graphDrawingSubgraphU D.Γ Q) L' A' B'
            (vertexPt D.Γ x') (vertexPt D.Γ y') ∧ L' ⊆ L ∧ L' \ D.Δ₀ ⊆ interior L := by
  have hNS := hcomp.1.1.2.1
  let U := range a ∪ range b
  have hU : U ⊆ N.Ω.bar := union_subset (range_subset_iff.mpr ha) (range_subset_iff.mpr hb)
  have hOwn {F : Fin r → Graph V E} (hF : ∀ i, IsGraphPathWithEnds S.G (F i) (a i) (b i))
      (hDis : Pairwise fun i j => Disjoint V(F i) V(F j)) (i : Fin r) :
      V(F i) ∩ U = {a i, b i} := by
    apply Subset.antisymm
    · rintro z ⟨hz, ⟨j, rfl⟩ | ⟨j, rfl⟩⟩
      · by_cases h : i = j
        · exact Or.inl (congrArg a h.symm)
        · exact (disjoint_left.mp (hDis h) hz (hF j).left_mem).elim
      · by_cases h : i = j
        · exact Or.inr (congrArg b h.symm)
        · exact (disjoint_left.mp (hDis h) hz (hF j).right_mem).elim
    · rintro z (rfl | rfl)
      · exact ⟨(hF i).left_mem, Or.inl (mem_range_self i)⟩
      · exact ⟨(hF i).right_mem, Or.inr (mem_range_self i)⟩
  have hExists : ∃ F : Fin r → Graph V E,
      (∀ i, IsGraphPathWithEnds S.G (F i) (a i) (b i) ∧ V(F i) ∩ U = {a i, b i}) ∧
      Pairwise (fun i j => Disjoint V(F i) V(F j)) := by
    obtain ⟨F, hF, hDis⟩ := hex
    exact ⟨F, fun i => ⟨hF i, hOwn hF hDis i⟩, hDis⟩
  obtain ⟨F, hF, hd, hMin, hmin⟩ := exists_linkage_blocking_ring_returns C
    (fun i => (hC.1 i).1.trans hNS) S.finite_E U a b hExists
  refine ⟨F, fun i => (hF i).1, hd, fun Q hQ hdQ => hMin Q (fun i => ⟨hQ i, hOwn hQ hdQ i⟩) hdQ, ?_⟩
  intro i j K L A B P x y w hP hPF hw hwK hK hKbd hΔ₀ hCo hL ear
  have hwD : ¬ graphDrawingVertexSet D.Γ w ⊆ K := by
    intro h
    exact hwK (h ((mem_vertexSet_iff D.Γ (hP.le.vertexSet_mono hw)).mpr rfl))
  have ear' := ear
  rw [← vertexEquiv_eq_vertexPt D.Γ ⟨x, hP.le.vertexSet_mono hP.left_mem⟩,
    ← vertexEquiv_eq_vertexPt D.Γ ⟨y, hP.le.vertexSet_mono hP.right_mem⟩] at ear'
  obtain ⟨u, v, _, Q₀, T, hQC, hTP, hQ, hT, _, hQL, he⟩ :=
    exists_shortcut_for_deep_return D.Γ hC.1 hC.2.1 hK hKbd hΔ₀ hP hw hwD ear'
  obtain ⟨k, hk, q, hqQ, hqF⟩ := hmin i j (hTP.trans hPF) (hT.mono hNS) hQC (hQ.mono hNS)
    (hCo.mono hQC.vertexSet_mono hU) he
  have hqN := hQ.le.vertexSet_mono hqQ
  have hqU := vertexPt_mem_subgraphU D.Γ hqQ hQ.le
  have hqL : vertexPt D.Γ q ∈ interior L := by
    rw [interior_eq_discInt_plane ear.disc]
    refine ⟨hQL hqU, ?_⟩
    rw [ear.bdL]
    rintro (h | h)
    · have hqi := hΔ₀ (Surface.discBd_subset _ (ear.A_subset h))
      rw [interior_eq_discInt_plane hK] at hqi
      exact hqi.2 (hKbd.symm ▸ graphDrawingSubgraphU_mono D.Γ hQC hqU)
    · exact disjoint_left.mp (hd hk.symm) (hPF.vertexSet_mono
        (mem_vertexSet_of_vertexPt_mem D.Γ hP.le hqN h)) hqF
  obtain ⟨Q, x', y', hQF, hq, hQp, hne, hx', hy', hd', L', A', B', hE', hsub, ht⟩ :=
    exists_nested_return_of_blocker hcomp hclean hP.le ear hL (hF k).1 (ha k) (hb k)
      ((hd hk.symm).mono_left hPF.vertexSet_mono) hqF hqN hqL
  exact ⟨k, hk, Q, x', y', hQF, ⟨q, hq, hQC.vertexSet_mono hqQ⟩, hQp, hne,
    hx', hy', hd', L', A', B', hE', hsub, ht⟩

end Paper2.ExtTW2022
