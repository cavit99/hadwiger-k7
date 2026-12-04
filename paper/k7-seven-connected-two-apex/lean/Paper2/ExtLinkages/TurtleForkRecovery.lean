module

public import Paper2.ExtLinkages.TurtleForkTemplate
public import Paper2.ExtLinkages.TurtleForkExtraction
public import Paper2.ExtLinkages.ForkSpecial
import GraphMinor.GM09.Section4a
import GraphMinor.GM22.Section3

/-! Recover an opposite-leg turtle fork after its labelled pieces have
been rerouted, including a placement with singleton pendant pieces. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor.GM09 GraphMinor.GM22 GraphMinor.Surface

private def oppositeTag : Fin 10 → Fin 2 := ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0]

private theorem opposite_tag_edge :
    ∀ e : Fin 8, oppositeTag (oppositeA e) = oppositeTag (oppositeB e) := by decide

private def oppositeInc (e : Fin 8) (v : Fin 10) : Prop := oppositeA e = v ∨ oppositeB e = v

private def oppositeExposes (e : Fin 8) (v : Fin 10) : Prop :=
  ∃ z, oppositeInc e z ∧ (z = v ∨ ∃ f, oppositeLegForkTemplate.Joins f z v)

private theorem opposite_leaf_contacts {V E : Type} {S : Society V E} {fixed c : Fin 10 → V}
    (hc : oppositeLegForkTemplate.Placement fixed c)
    (P : SubdivisionPaths S.G c oppositeLegForkTemplate.a oppositeLegForkTemplate.b)
    {e : Fin 8} {v : Fin 10} (hx : c v ∈ V(P.path e)) : oppositeExposes e v := by
  obtain ⟨z, hz, he⟩ : ∃ z, oppositeInc e z ∧ c z = c v := by
    rcases (P.centres e).subset ⟨hx, mem_range_self v⟩ with he | he
    · exact ⟨oppositeA e, Or.inl rfl, he.symm⟩
    · exact ⟨oppositeB e, Or.inr rfl, he.symm⟩
  refine ⟨z, hz, ?_⟩
  by_cases hn : z = v
  · exact Or.inl hn
  · exact Or.inr (hc.2 z v hn he).2

private theorem opposite_leg_leaf_contacts :
    ∀ (e : Fin 8) (v : Fin 10), v.val < 7 → oppositeExposes e v →
      ((e = 0 ∨ e = 1) → v = 0 ∨ v = 2) ∧
      ((e = 2 ∨ e = 3) → v = 1 ∨ v = 3) ∧
      (e = 5 → v = 5) := by
  unfold oppositeExposes oppositeInc TargetTemplate.Joins
  change ∀ (e : Fin 8) (v : Fin 10), v.val < 7 →
    (∃ z, (oppositeA e = z ∨ oppositeB e = z) ∧ (z = v ∨ ∃ f,
      (oppositeA f = z ∧ oppositeB f = v) ∨ (oppositeA f = v ∧ oppositeB f = z))) →
    ((e = 0 ∨ e = 1) → v = 0 ∨ v = 2) ∧
      ((e = 2 ∨ e = 3) → v = 1 ∨ v = 3) ∧ (e = 5 → v = 5)
  decide

private theorem opposite_ends_distinct {V : Type} {fixed c : Fin 10 → V}
    (hc : oppositeLegForkTemplate.Placement fixed c)
    {u v : Fin 10} (hu : u.val < 7) (hv : v.val < 7) (hne : u ≠ v) : c u ≠ c v := by
  intro h
  rcases (hc.2 u v hne h).1 with h | h
  · exact h.2 hv
  · exact h.2 hu

private theorem opposite_meet {V E : Type} {S : Society V E} {fixed c : Fin 10 → V}
    (hc : oppositeLegForkTemplate.Placement fixed c)
    (P : SubdivisionPaths S.G c oppositeLegForkTemplate.a oppositeLegForkTemplate.b)
    {e f : Fin 8} (hef : e ≠ f) {v : Fin 10}
    (he : oppositeInc e v) (hf : oppositeInc f v)
    (honly : ∀ z, oppositeInc e z → oppositeInc f z → z = v) :
    V(P.path e) ∩ V(P.path f) = {c v} :=
  oppositeLegForkTemplate.piece_contact_eq hc P hef he hf honly

private theorem opposite_disj {V E : Type} {S : Society V E} {fixed c : Fin 10 → V}
    (hc : oppositeLegForkTemplate.Placement fixed c)
    (P : SubdivisionPaths S.G c oppositeLegForkTemplate.a oppositeLegForkTemplate.b)
    {e f : Fin 8} (hef : e ≠ f) (hnone : ∀ v, oppositeInc e v → ¬ oppositeInc f v) :
    Disjoint V(P.path e) V(P.path f) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨v, he, hf, _⟩ := oppositeLegForkTemplate.common_endpoint_of_piece_contact hc P hef ⟨hx, hy⟩
  exact hnone v he hf

/-- An opposite-leg template with its original leaf order has no
exterior path joining distinct boundary leaves outside a sufficiently
deep reserve, unless the original society already has a six-clique
minor. The statement applies after moving the three junctions. -/
theorem opposite_leg_fork_template_outer_dichotomy :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V E : Type} {S T : Society V E} {N : Neighborhood V E}
      {D : Presentation N} {s : ℕ} {R : Fin s → Graph V E} {i : Fin s}
      (cut : NestCut D R i) {fixed c : Fin 10 → V},
      L ≤ i.val → S.IsComposition T N → IsClosedDisc D.Δ₀ → N.IsNest D R →
      S.Ω.IsClockwiseSeq [c 0, c 1, c 2, c 3, c 4, c 5, c 6] →
      S.Ω.bar ⊆ range (fun v : Fin 7 => c (v.castAdd 3)) →
      oppositeLegForkTemplate.Placement fixed c →
      ∀ P : SubdivisionPaths S.G c oppositeLegForkTemplate.a oppositeLegForkTemplate.b,
      IsMinor (clique 6) S.G.toSimpleGraph ∨
        ∀ {J : Graph V E} {x y : V}, J ≤ P.supportGraph → IsGraphPathWithEnds cut.outer.G J x y →
          x ∈ S.Ω.bar → y ∈ S.Ω.bar → x = y := by
  obtain ⟨L, hL, hK₆⟩ := turtle_opposite_leg_fork_outer_dichotomy
  refine ⟨L, hL, ?_⟩
  intro V E S T N D s R i cut fixed c hLi hcomp hD hR horder hbar hc P
  have at_leaf {x : V} (hx : x ∈ S.Ω.bar) : ∃ v : Fin 10, v.val < 7 ∧ c v = x := by
    obtain ⟨u, hu⟩ := hbar hx
    exact ⟨u.castAdd 3, u.isLt, hu⟩
  have hbar' : S.Ω.bar ⊆ range c := by
    intro x hx
    obtain ⟨u, _, hu⟩ := at_leaf hx
    exact ⟨u, hu⟩
  have meet {e f : Fin 8} {v : Fin 10} (hef : e ≠ f)
      (he : oppositeInc e v) (hf : oppositeInc f v)
      (honly : ∀ z, oppositeInc e z → oppositeInc f z → z = v) :
      V(P.path e) ∩ V(P.path f) = {c v} := opposite_meet hc P hef he hf honly
  have disj {e f : Fin 8} (hef : e ≠ f) (hnone : ∀ v, oppositeInc e v → ¬ oppositeInc f v) :
      Disjoint V(P.path e) V(P.path f) := opposite_disj hc P hef hnone
  have m₀₁ := meet (e := 0) (f := 1) (v := 7) (by decide) (Or.inr rfl) (Or.inl rfl)
    (by unfold oppositeInc; decide)
  have m₂₃ := meet (e := 2) (f := 3) (v := 8) (by decide) (Or.inr rfl) (Or.inl rfl)
    (by unfold oppositeInc; decide)
  let L₀ := subgraphUnion S.G (P.path 0) (P.path 1)
  let L₁ := subgraphUnion S.G (P.path 2) (P.path 3)
  let K := P.path 4
  let A := P.path 5
  let B := P.path 6
  let C := P.path 7
  have hL₀' : IsGraphPathWithEnds S.G L₀ (c 0) (c 2) :=
    (P.ends 0).subgraphUnion (P.ends 1) m₀₁
  have hL₁' : IsGraphPathWithEnds S.G L₁ (c 1) (c 3) :=
    (P.ends 2).subgraphUnion (P.ends 3) m₂₃
  have hL₀ : IsBump S L₀ (c 0) (c 2) := by
    refine ⟨⟨hL₀', opposite_ends_distinct hc (by decide) (by decide) (by decide),
      horder.2.1 _ (by simp), horder.2.1 _ (by simp)⟩, ?_⟩
    rintro x ⟨hx, hxbar⟩
    obtain ⟨v, hv, rfl⟩ := at_leaf hxbar
    have h := opposite_leg_leaf_contacts (v := v)
    rcases hx with hx | hx
    · rcases (h 0 hv (opposite_leaf_contacts hc P hx)).1 (Or.inl rfl) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases (h 1 hv (opposite_leaf_contacts hc P hx)).1 (Or.inr rfl) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hL₁ : IsBump S L₁ (c 1) (c 3) := by
    refine ⟨⟨hL₁', opposite_ends_distinct hc (by decide) (by decide) (by decide),
      horder.2.1 _ (by simp), horder.2.1 _ (by simp)⟩, ?_⟩
    rintro x ⟨hx, hxbar⟩
    obtain ⟨v, hv, rfl⟩ := at_leaf hxbar
    have h := opposite_leg_leaf_contacts (v := v)
    rcases hx with hx | hx
    · rcases (h 2 hv (opposite_leaf_contacts hc P hx)).2.1 (Or.inl rfl) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases (h 3 hv (opposite_leaf_contacts hc P hx)).2.1 (Or.inr rfl) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hK : IsBump S K (c 4) (c 6) :=
    ⟨⟨P.ends 4, opposite_ends_distinct hc (by decide) (by decide) (by decide),
      horder.2.1 _ (by simp), horder.2.1 _ (by simp)⟩, fun _ hx =>
        (P.centres 4).subset ⟨hx.1, hbar' hx.2⟩⟩
  have hA : IsGraphPathWithEnds S.G A (c 9) (c 5) := (P.ends 5).symm
  have hB : IsGraphPathWithEnds S.G B (c 9) (c 7) := P.ends 6
  have hC : IsGraphPathWithEnds S.G C (c 9) (c 8) := P.ends 7
  have hAB : V(A) ∩ V(B) = {c 9} :=
    meet (by decide) (Or.inr rfl) (Or.inl rfl) (by unfold oppositeInc; decide)
  have hAC : V(A) ∩ V(C) = {c 9} :=
    meet (by decide) (Or.inr rfl) (Or.inl rfl) (by unfold oppositeInc; decide)
  have hBC : V(B) ∩ V(C) = {c 9} :=
    meet (by decide) (Or.inl rfl) (Or.inl rfl) (by unfold oppositeInc; decide)
  have hApure : V(A) ∩ S.Ω.bar ⊆ {c 5} := by
    rintro x ⟨hx, hxbar⟩
    obtain ⟨v, hv, rfl⟩ := at_leaf hxbar
    have he := (opposite_leg_leaf_contacts 5 v hv (opposite_leaf_contacts hc P hx)).2.2 rfl
    exact mem_singleton_iff.mpr (congrArg c he)
  have hBpure : V(B) ∩ S.Ω.bar ⊆ {c 9, c 7} := fun _ hx => (P.centres 6).subset ⟨hx.1, hbar' hx.2⟩
  have hCpure : V(C) ∩ S.Ω.bar ⊆ {c 9, c 8} := fun _ hx => (P.centres 7).subset ⟨hx.1, hbar' hx.2⟩
  have d {e f : Fin 8} (h : e ≠ f) (hn : ∀ v, oppositeInc e v → ¬ oppositeInc f v) :
      Disjoint V(P.path e) V(P.path f) := disj h hn
  have hL₀L₁ : Disjoint V(L₀) V(L₁) := by
    change Disjoint (V(P.path 0) ∪ V(P.path 1)) (V(P.path 2) ∪ V(P.path 3))
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨d (by decide) (by unfold oppositeInc; decide), d (by decide) (by unfold oppositeInc; decide)⟩,
      d (by decide) (by unfold oppositeInc; decide), d (by decide) (by unfold oppositeInc; decide)⟩
  have away₀ {j : Fin 8} (hj : j ≠ 0) (hj' : j ≠ 1)
      (h₀ : ∀ v, oppositeInc j v → ¬ oppositeInc 0 v) (h₁ : ∀ v, oppositeInc j v → ¬ oppositeInc 1 v) :
      Disjoint V(P.path j) V(L₀) := disjoint_union_right.mpr ⟨d hj h₀, d hj' h₁⟩
  have away₁ {j : Fin 8} (hj : j ≠ 2) (hj' : j ≠ 3)
      (h₂ : ∀ v, oppositeInc j v → ¬ oppositeInc 2 v) (h₃ : ∀ v, oppositeInc j v → ¬ oppositeInc 3 v) :
      Disjoint V(P.path j) V(L₁) := disjoint_union_right.mpr ⟨d hj h₂, d hj' h₃⟩
  have hAL₀ : Disjoint V(A) V(L₀) := away₀ (by decide) (by decide)
    (by unfold oppositeInc; decide) (by unfold oppositeInc; decide)
  have hAL₁ : Disjoint V(A) V(L₁) := away₁ (by decide) (by decide)
    (by unfold oppositeInc; decide) (by unfold oppositeInc; decide)
  have hBL₁ : Disjoint V(B) V(L₁) := away₁ (by decide) (by decide)
    (by unfold oppositeInc; decide) (by unfold oppositeInc; decide)
  have hCL₀ : Disjoint V(C) V(L₀) := away₀ (by decide) (by decide)
    (by unfold oppositeInc; decide) (by unfold oppositeInc; decide)
  have hKL₀ : Disjoint V(K) V(L₀) := away₀ (by decide) (by decide)
    (by unfold oppositeInc; decide) (by unfold oppositeInc; decide)
  have hKL₁ : Disjoint V(K) V(L₁) := away₁ (by decide) (by decide)
    (by unfold oppositeInc; decide) (by unfold oppositeInc; decide)
  have hKA : Disjoint V(K) V(A) := d (by decide) (by unfold oppositeInc; decide)
  have hKB : Disjoint V(K) V(B) := d (by decide) (by unfold oppositeInc; decide)
  have hKC : Disjoint V(K) V(C) := d (by decide) (by unfold oppositeInc; decide)
  have hB0 : V(B) ∩ V(P.path 0) = {c 7} :=
    meet (by decide) (Or.inr rfl) (Or.inr rfl) (by unfold oppositeInc; decide)
  have hB1 : V(B) ∩ V(P.path 1) = {c 7} :=
    meet (by decide) (Or.inr rfl) (Or.inl rfl) (by unfold oppositeInc; decide)
  have hC2 : V(C) ∩ V(P.path 2) = {c 8} :=
    meet (by decide) (Or.inr rfl) (Or.inr rfl) (by unfold oppositeInc; decide)
  have hC3 : V(C) ∩ V(P.path 3) = {c 8} :=
    meet (by decide) (Or.inr rfl) (Or.inl rfl) (by unfold oppositeInc; decide)
  have hBL₀ : V(B) ∩ V(L₀) = {c 7} := by
    rw [show V(L₀) = V(P.path 0) ∪ V(P.path 1) from rfl, inter_union_distrib_left, hB0, hB1, union_self]
  have hCL₁ : V(C) ∩ V(L₁) = {c 8} := by
    rw [show V(L₁) = V(P.path 2) ∪ V(P.path 3) from rfl, inter_union_distrib_left, hC2, hC3, union_self]
  have hpw : c 7 ≠ c 9 := by
    intro he
    rcases (hc.2 7 9 (by decide) he).1 with h | h
    · exact (by decide : ¬ (7 : ℕ) < 7) h.1
    · exact (by decide : ¬ (9 : ℕ) < 7) h.1
  have hqw : c 8 ≠ c 9 := by
    intro he
    rcases (hc.2 8 9 (by decide) he).1 with h | h
    · exact (by decide : ¬ (8 : ℕ) < 7) h.1
    · exact (by decide : ¬ (9 : ℕ) < 7) h.1
  obtain ⟨F, hFS, hF, hFK, hFbar, hL₀F, hL₁F, hAF, hBF, hCF⟩ :=
    opposite_leg_fork_component hL₀ hL₁ hL₀L₁ hA hB hC hAB hAC hBC hApure hBpure hCpure hAL₀
      hAL₁ hBL₀ hBL₁ hCL₀ hCL₁ hKL₀ hKL₁ hKA hKB hKC
  rcases hK₆ cut hLi hcomp hD hR horder hF hFK hFbar hL₀ hL₁ hL₀F hL₁F hL₀L₁ hK
    hA hB hC hAF hBF hCF hpw hqw hAB hAC hBC hApure hAL₀ hAL₁ hBL₀ hBL₁ hCL₀ hCL₁ with hm | hf
  · exact Or.inl hm
  have part_le {z : Fin 2} {H : Graph V E} (hH : H ≤ S.G)
      (hpart : ∀ e : {e : Fin 8 | oppositeTag (oppositeA e) = z}, P.path e.val ≤ H) :
      P.taggedPart oppositeTag z ≤ H := by
    refine ⟨?_, fun e x y he => ?_⟩
    · rw [P.vertexSet_taggedPart]
      exact iUnion_subset fun e => (hpart e).vertexSet_mono
    · let pieces (k : {k : Fin 8 | oppositeTag (oppositeLegForkTemplate.a k) = z}) := P.path k.val
      have he' := (isLink_subgraphUnionFamily_iff (G := S.G) (C := pieces) bot_le
        (fun k => (P.ends k.val).le)).mp he
      rcases he'.1 with he₀ | heP
      · exact (notMem_empty e he₀).elim
      · obtain ⟨k, hk⟩ := mem_iUnion.mp heP
        exact (hH.isLink_iff ((hpart k).edgeSet_mono hk)).mpr he'.2
  have part₀ : P.taggedPart oppositeTag 0 ≤ F := by
    have each (k : Fin 8) (hk : k ≠ 4) : P.path k ≤ F := by
      fin_cases k
      · exact (le_subgraphUnion_left (P.ends 0).le (P.ends 1).le).trans hL₀F
      · exact (le_subgraphUnion_right (P.ends 0).le (P.ends 1).le).trans hL₀F
      · exact (le_subgraphUnion_left (P.ends 2).le (P.ends 3).le).trans hL₁F
      · exact (le_subgraphUnion_right (P.ends 2).le (P.ends 3).le).trans hL₁F
      · exact (hk rfl).elim
      · exact hAF
      · exact hBF
      · exact hCF
    apply part_le hFS
    intro e
    apply each e.val
    intro he
    have hz := e.property
    change oppositeTag (oppositeA e.val) = 0 at hz
    rw [he] at hz
    exact (by decide : (1 : Fin 2) ≠ 0) hz
  have part₁ : P.taggedPart oppositeTag 1 ≤ K := by
    apply part_le hK.1.1.le
    intro e
    have test : ∀ k : Fin 8, oppositeTag (oppositeA k) = 1 → k = 4 := by decide
    rw [test e.val e.property]
  let U := subgraphUnion S.G (P.path 0) B
  have hU : IsGraphPathWithEnds S.G U (c 0) (c 9) :=
    (P.ends 0).subgraphUnion hB.symm (inter_comm _ _ ▸ hB0)
  have hUA : V(U) ∩ V(A) = {c 9} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hU.right_mem, hA.left_mem⟩)
    rintro x ⟨hx | hx, hxa⟩
    · exact (Set.disjoint_left.mp (d (e := 0) (f := 5) (by decide) (by unfold oppositeInc; decide)) hx hxa).elim
    · exact hAB ▸ ⟨hxa, hx⟩
  let W := subgraphUnion S.G U A
  have hW : S.IsOmegaPathWithEnds W (c 0) (c 5) :=
    ⟨hU.subgraphUnion hA hUA, opposite_ends_distinct hc (by decide) (by decide) (by decide),
      horder.2.1 _ (by simp), horder.2.1 _ (by simp)⟩
  have hWK : Disjoint V(W) V(K) := by
    change Disjoint ((V(P.path 0) ∪ V(B)) ∪ V(A)) V(K)
    exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨d (by decide) (by unfold oppositeInc; decide), hKB.symm⟩, hKA.symm⟩
  obtain ⟨T', hcomp', _, _, _⟩ := cut.compose hcomp
  let D' := cut.outerPresentation
  have hrural : cut.outer.IsRural :=
    ⟨D'.Γ, D'.Δ, D'.Δ₀, D'.isClosedDisc_Δ, D'.Δ₀_subset_Δ, D'.U_subset,
      D'.mem_bd_Δ_iff, D'.mem_bd_Δ₀_iff, D'.agrees_Δ, D'.agrees_Δ₀⟩
  have hcr : S.Ω.Crosses (c 0) (c 5) (c 4) (c 6) := Or.inl (horder.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hKout : ¬ K ≤ cut.outer.G :=
    crossed_boundary_path_leaves_neighborhood hcomp' hrural hK.1 hW hWK.symm hcr.symm
  right
  intro J x y hJP hJ hx hy
  by_contra hne
  obtain ⟨z, hz⟩ := oppositeLegForkTemplate.path_le_one_taggedPart hc P opposite_tag_edge
    (hJ.mono hcomp'.1.1.2.1) hne hJP
  fin_cases z
  · exact hne (hf (hz.trans part₀) hJ hx hy)
  · have hJK := hz.trans part₁
    have hx' := hK.2 ⟨hJK.vertexSet_mono hJ.left_mem, hx⟩
    have hy' := hK.2 ⟨hJK.vertexSet_mono hJ.right_mem, hy⟩
    have hJS := hJ.mono hcomp'.1.1.2.1
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact hne rfl
    · exact hKout ((hK.1.1.eq_of_le_of_same_ends hJS hJK) ▸ hJ.le)
    · exact hKout ((hK.1.1.eq_of_le_of_same_ends hJS.symm hJK) ▸ hJ.le)
    · exact hne rfl

end Paper2.ExtLinkages
