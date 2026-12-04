module

public import Paper2.ExtKNTW18.Society
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section3a

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type} {S : Society V E}

private theorem exists_external_edge_of_walk {ι : Type} {G : Graph V E} (F : ι → Graph V E)
    (hF : ∀ i, F i ≤ G) (hdis : Pairwise fun i j => Disjoint V(F i) V(F j))
    {i : ι} {a b : V} (W : GraphWalk G a b) (ha : a ∈ V(F i)) (hb : b ∉ V(F i)) :
    ∃ e ∈ W.edges, e ∉ ⋃ j, E(F j) := by
  induction W with
  | nil => exact (hb ha).elim
  | @cons a x b e he W ih =>
    by_cases hx : x ∈ V(F i)
    · obtain ⟨f, hf, hnot⟩ := ih hx hb
      exact ⟨f, List.mem_cons_of_mem _ hf, hnot⟩
    · refine ⟨e, List.mem_cons_self, ?_⟩
      intro h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      have hlink := ((hF j).isLink_iff hj).mpr he
      by_cases hji : i = j
      · exact hx (hji ▸ hlink.right_mem)
      · exact Set.disjoint_left.mp (hdis hji) ha hlink.left_mem

private theorem exists_external_edge_of_path {ι : Type} (F : ι → Graph V E)
    (hF : ∀ i, F i ≤ S.G) (hdis : Pairwise fun i j => Disjoint V(F i) V(F j))
    {i : ι} {a b : V} {P : Graph V E} (hP : IsGraphPathWithEnds S.G P a b)
    (ha : a ∈ V(F i)) (hb : b ∉ V(F i)) : ∃ e ∈ E(P), e ∉ ⋃ j, E(F j) := by
  obtain ⟨hle, W, _, _, hE⟩ := hP
  obtain ⟨W', _, hedges⟩ := exists_walk_up_of_le hle W
  obtain ⟨e, he, hnot⟩ := exists_external_edge_of_walk F hF hdis W' ha hb
  exact ⟨e, hE.symm ▸ hedges ▸ he, hnot⟩

private theorem improve_cross {ι : Type} (F : ι → Graph V E)
    (hF : ∀ i, F i ≤ S.G) (hdis : Pairwise fun i j => Disjoint V(F i) V(F j))
    {P Q R : Graph V E} {a b c d w x : V}
    (hp : S.IsOmegaPathWithEnds P a b) (hq : S.IsOmegaPathWithEnds Q c d)
    (hPQ : Disjoint V(P) V(Q)) (hcross : S.Ω.Crosses a b c d)
    {i : ι} (ha : a ∉ V(F i)) (hb : b ∉ V(F i)) (hw : w ∈ S.Ω.bar)
    (hR : IsGraphPathWithEnds S.G R w x) (hRF : R ≤ F i) (hx : x ∈ V(P))
    (hinter : V(R) ∩ (V(P) ∪ V(Q)) = {x}) :
    ∃ P', S.IsCross P' Q ∧ ((E(P') ∪ E(Q)) \ ⋃ j, E(F j)).ncard <
      ((E(P) ∪ E(Q)) \ ⋃ j, E(F j)).ncard := by
  let M : Set E := ⋃ j, E(F j)
  have hxF := hRF.vertexSet_mono hR.right_mem
  have hdRQ : Disjoint V(R) V(Q) := by
    apply Set.disjoint_left.mpr
    intro z hzR hzQ
    have hz : z ∈ ({x} : Set V) := hinter ▸ And.intro hzR (Or.inr hzQ)
    exact Set.disjoint_left.mp hPQ hx (hz ▸ hzQ)
  have hwcd : w ∉ ({c, d} : Set V) := by
    rintro (rfl | rfl)
    · exact Set.disjoint_left.mp hdRQ hR.left_mem hq.1.left_mem
    · exact Set.disjoint_left.mp hdRQ hR.left_mem hq.1.right_mem
  have hwint : w ∈ S.Ω.interval c d ∪ S.Ω.interval d c := by
    rw [S.Ω.interval_union_interval_swap hq.2.2.1 hq.2.2.2 hq.2.1]
    exact ⟨hw, hwcd⟩
  obtain ⟨L, T, hLP, hTP, hL, hT, _, _, hLT⟩ := hp.1.exists_split_at hx
  have replace {K J : Graph V E} {v₁ v₂ : V}
      (hK : IsGraphPathWithEnds P K x v₁) (hKP : K ≤ P)
      (hJ : IsGraphPathWithEnds P J x v₂) (hJP : J ≤ P)
      (hdisKJ : Disjoint E(K) E(J)) (hv₁ : v₁ ∈ S.Ω.bar)
      (hv₁F : v₁ ∉ V(F i)) (hv₂F : v₂ ∉ V(F i))
      (hc' : S.Ω.Crosses w v₁ c d) :
      ∃ P', S.IsCross P' Q ∧ ((E(P') ∪ E(Q)) \ M).ncard <
        ((E(P) ∪ E(Q)) \ M).ncard := by
    have hk : IsGraphPathWithEnds S.G K x v₁ := hK.mono hp.1.le
    have hrk : V(R) ∩ V(K) = {x} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr (show x ∈ V(R) ∩ V(K) from
        ⟨hR.right_mem, hk.left_mem⟩))
      rintro z ⟨hzR, hzK⟩
      exact hinter ▸ And.intro hzR (Or.inl (hKP.vertexSet_mono hzK))
    let P' := subgraphUnion S.G R K
    have hP' : IsGraphPathWithEnds S.G P' w v₁ := hR.subgraphUnion hk hrk
    have hd' : Disjoint V(P') V(Q) := by
      change Disjoint V(subgraphUnion S.G R K) V(Q)
      rw [vertexSet_subgraphUnion]
      exact disjoint_union_left.mpr ⟨hdRQ, hPQ.mono_left hKP.vertexSet_mono⟩
    have hwv : w ≠ v₁ := fun he => hv₁F (he ▸ hRF.vertexSet_mono hR.left_mem)
    refine ⟨P', ⟨hd', w, v₁, c, d, ⟨hP', hwv, hw, hv₁⟩, hq, hc'⟩, ?_⟩
    have hE : E(P') = E(R) ∪ E(K) := edgeSet_subgraphUnion hR.le hk.le
    have hRM : E(R) ⊆ M := hRF.edgeSet_mono.trans (subset_iUnion (fun j => E(F j)) i)
    have hsub : (E(P') ∪ E(Q)) \ M ⊆ (E(P) ∪ E(Q)) \ M := by
      rw [hE]
      rintro e ⟨(he | he) | he, hn⟩
      · exact (hn (hRM he)).elim
      · exact ⟨Or.inl (hKP.edgeSet_mono he), hn⟩
      · exact ⟨Or.inr he, hn⟩
    have hfin : ((E(P) ∪ E(Q)) \ M).Finite := S.finite_E.subset
      (sdiff_subset.trans (union_subset hp.1.le.edgeSet_mono hq.1.le.edgeSet_mono : E(P) ∪ E(Q) ⊆ E(S.G)))
    refine ncard_lt_ncard ⟨hsub, ?_⟩ hfin
    intro hrev
    obtain ⟨e, he, hn⟩ := exists_external_edge_of_path F hF hdis
      (hJ.mono hp.1.le) hxF hv₂F
    have heP := hJP.edgeSet_mono he
    have he' := hrev ⟨Or.inl heP, hn⟩
    rw [hE] at he'
    rcases he'.1 with (heR | heK) | heQ
    · exact hn (hRM heR)
    · exact Set.disjoint_left.mp hdisKJ heK he
    · obtain ⟨u, v, hl⟩ := S.G.exists_isLink_of_mem_edgeSet (hp.1.le.edgeSet_mono heP)
      exact Set.disjoint_left.mp hPQ ((hp.1.le.isLink_iff heP).mpr hl).left_mem
        ((hq.1.le.isLink_iff heQ).mpr hl).left_mem
  have hsplit := S.Ω.crosses_iff_interval.mp (CyclicPerm.Crosses.symm S.Ω hcross)
  have keepLeft (hc' : S.Ω.Crosses w a c d) :=
    replace hL.symm hLP hT hTP hLT hp.2.2.1 ha hb hc'
  have keepRight (hc' : S.Ω.Crosses w b c d) :=
    replace hT hTP hL.symm hLP hLT.symm hp.2.2.2 hb ha hc'
  rcases hwint with hwi | hwi <;> rcases hsplit with ⟨ha', hb'⟩ | ⟨hb', ha'⟩
  · exact keepRight (CyclicPerm.Crosses.symm S.Ω (S.Ω.crosses_iff_interval.mpr (Or.inl ⟨hwi, hb'⟩)))
  · exact keepLeft (CyclicPerm.Crosses.symm S.Ω (S.Ω.crosses_iff_interval.mpr (Or.inl ⟨hwi, ha'⟩)))
  · exact keepLeft (CyclicPerm.Crosses.symm S.Ω (S.Ω.crosses_iff_interval.mpr (Or.inr ⟨ha', hwi⟩)))
  · exact keepRight (CyclicPerm.Crosses.symm S.Ω (S.Ω.crosses_iff_interval.mpr (Or.inr ⟨hb', hwi⟩)))

/-- If every vertex of each of a family of disjoint pieces can reach the
boundary within its piece, some cross meets only pieces containing one of its
four feet. The minimised quantity is the number of edges outside the pieces. -/
theorem exists_cross_meeting_only_pieces_at_feet {ι : Type} (F : ι → Graph V E)
    (hF : ∀ i, F i ≤ S.G) (hdis : Pairwise fun i j => Disjoint V(F i) V(F j))
    (hroots : ∀ i x, x ∈ V(F i) → ∃ w ∈ S.Ω.bar, Nonempty (GraphWalk (F i) w x))
    (hcross : ∃ P Q, S.IsCross P Q) :
    ∃ P Q a b c d, S.IsOmegaPathWithEnds P a b ∧ S.IsOmegaPathWithEnds Q c d ∧
      Disjoint V(P) V(Q) ∧ S.Ω.Crosses a b c d ∧
      ∀ i, ((V(P) ∪ V(Q)) ∩ V(F i)).Nonempty →
        a ∈ V(F i) ∨ b ∈ V(F i) ∨ c ∈ V(F i) ∨ d ∈ V(F i) := by
  classical
  let cost (P Q : Graph V E) := ((E(P) ∪ E(Q)) \ ⋃ j, E(F j)).ncard
  have hex : ∃ n, ∃ P Q, S.IsCross P Q ∧ cost P Q = n := by
    obtain ⟨P, Q, h⟩ := hcross
    exact ⟨cost P Q, P, Q, h, rfl⟩
  obtain ⟨P, Q, ⟨hPQ, a, b, c, d, hp, hq, hc⟩, hmin⟩ := Nat.find_spec hex
  refine ⟨P, Q, a, b, c, d, hp, hq, hPQ, hc, ?_⟩
  rintro i ⟨v, hv, hvF⟩
  by_contra! h
  obtain ⟨w, hw, ⟨W⟩⟩ := hroots i v hvF
  obtain ⟨z, hz, x, hx, R, hR, _, hft⟩ :=
    exists_isFromToPathWithEnds_of_walk W (X := S.Ω.bar) (Y := V(P) ∪ V(Q)) hw hv
  have hRF := hR.trans (walkSubgraph_le W)
  have hr := hft.1.mono (hF i)
  rcases hx with hx | hx
  · obtain ⟨P', hp', hlt⟩ := improve_cross F hF hdis hp hq hPQ hc h.1 h.2.1 hz hr hRF hx hft.2.2
    exact (not_lt_of_ge (Nat.find_min' hex ⟨P', Q, hp', rfl⟩)) (hmin ▸ hlt)
  · have he : V(R) ∩ (V(Q) ∪ V(P)) = {x} := union_comm V(Q) V(P) ▸ hft.2.2
    obtain ⟨Q', hq', hlt⟩ := improve_cross F hF hdis hq hp hPQ.symm
      (CyclicPerm.Crosses.symm S.Ω hc) h.2.2.1 h.2.2.2 hz hr hRF hx he
    have hcomm (A B : Graph V E) : cost A B = cost B A := by
      dsimp only [cost]
      rw [union_comm]
    change cost Q' P < cost Q P at hlt
    rw [hcomm Q P] at hlt
    exact (not_lt_of_ge (Nat.find_min' hex ⟨Q', P, hq', rfl⟩)) (hmin ▸ hlt)

/-- A cross can be chosen disjoint from all but four of the
pairwise disjoint pieces with paths to the boundary. -/
theorem exists_cross_avoiding_most_pieces {m : ℕ} (F : Fin m → Graph V E)
    (hF : ∀ i, F i ≤ S.G) (hdis : Pairwise fun i j => Disjoint V(F i) V(F j))
    (hroots : ∀ i x, x ∈ V(F i) → ∃ w ∈ S.Ω.bar, Nonempty (GraphWalk (F i) w x))
    (hcross : ∃ P Q, S.IsCross P Q) :
    ∃ (P Q : Graph V E) (I : Finset (Fin m)), S.IsCross P Q ∧ I.card ≤ 4 ∧
      ∀ i ∉ I, Disjoint (V(P) ∪ V(Q)) V(F i) := by
  classical
  obtain ⟨P, Q, a, b, c, d, hP, hQ, hPQ, hcr, hhits⟩ :=
    exists_cross_meeting_only_pieces_at_feet F hF hdis hroots hcross
  let I := Finset.univ.filter fun i => ((V(P) ∪ V(Q)) ∩ V(F i)).Nonempty
  have select (i : I) : ∃ y ∈ V(F i), y ∈ ({a, b, c, d} : Set V) := by
    rcases hhits i (Finset.mem_filter.mp i.property).2 with h | h | h | h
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
    have h₁ := ncard_insert_le a ({b, c, d} : Set V)
    have h₂ := ncard_insert_le b ({c, d} : Set V)
    have h₃ := ncard_insert_le c ({d} : Set V)
    rw [ncard_singleton] at h₃
    omega
  refine ⟨P, Q, I, ⟨hPQ, a, b, c, d, hP, hQ, hcr⟩, hcard, ?_⟩
  intro i hi
  exact Set.disjoint_left.mpr fun w hw hwF =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hwF⟩)

end Paper2.ExtKNTW18
