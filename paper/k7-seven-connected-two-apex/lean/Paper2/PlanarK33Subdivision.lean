module

public import Paper2.PathSideArc
public import Paper2.External

/-! The planar bipartite Euler bound excludes a literal K₃,₃ subdivision. -/

@[expose] public section

namespace Paper2

open Set SimpleGraph GraphMinor

variable {V : Type} {G : SimpleGraph V}

/-- A literal subdivision with all nine internally disjoint paths. -/
structure K33Subdivision (G : SimpleGraph V) where
  vertex : (Fin 3 ⊕ Fin 3) ↪ V
  walk : ∀ i j, G.Walk (vertex (.inl i)) (vertex (.inr j))
  isPath : ∀ i j, (walk i j).IsPath
  shared : ∀ {i j k l}, (i, j) ≠ (k, l) → ∀ x ∈ (walk i j).support,
    x ∈ (walk k l).support → (i = k ∧ x = vertex (.inl i)) ∨ (j = l ∧ x = vertex (.inr j))

namespace K33Subdivision

variable (S : K33Subdivision G)

private theorem path_length (i j : Fin 3) : 0 < (S.walk i j).length :=
  Walk.not_nil_iff_lt_length.mp (fun hn => by
    have h := S.vertex.injective hn.eq
    cases h)

private def line (E : HP25.PlaneEmbedding G univ) (i j : Fin 3) : Set ℂ :=
  DrawnPath.lines E (S.walk i j) (S.walk i j).length

private theorem isLine (E : HP25.PlaneEmbedding G univ) (i j : Fin 3) :
    Surface.IsLineWithEnds (S.line E i j) (E.pt (S.vertex (.inl i))) (E.pt (S.vertex (.inr j))) := by
  have h := DrawnPath.isLine_lines E (S.walk i j) (S.isPath i j) (subset_univ _)
    (S.path_length i j) le_rfl
  rwa [Walk.getVert_length] at h

private theorem vertex_avoid (E : HP25.PlaneEmbedding G univ) (i j : Fin 3)
    (w : Fin 3 ⊕ Fin 3) (h : E.pt (S.vertex w) ∈ S.line E i j) : w = .inl i ∨ w = .inr j := by
  have hWalk := DrawnPath.vertex_on_lines E (S.walk i j) (subset_univ _) (mem_univ _) h
  cases w with
  | inl k =>
    by_cases hki : k = i
    · exact Or.inl (congrArg Sum.inl hki)
    have hne : (i, j) ≠ (k, 0) := fun h => hki (Prod.mk.inj h).1.symm
    rcases S.shared hne _ hWalk (S.walk k 0).start_mem_support with ⟨he, _⟩ | ⟨_, he⟩
    · exact (hki he.symm).elim
    · cases S.vertex.injective he
  | inr k =>
    by_cases hkj : k = j
    · exact Or.inr (congrArg Sum.inr hkj)
    have hne : (i, j) ≠ (0, k) := fun h => hkj (Prod.mk.inj h).2.symm
    rcases S.shared hne _ hWalk (S.walk 0 k).end_mem_support with ⟨_, he⟩ | ⟨he, _⟩
    · cases S.vertex.injective he
    · exact (hkj he.symm).elim

private theorem lines_meet (E : HP25.PlaneEmbedding G univ) {i j k l : Fin 3}
    (hne : (i, j) ≠ (k, l)) {z : ℂ} (h : z ∈ S.line E i j ∩ S.line E k l) :
    (i = k ∧ z = E.pt (S.vertex (.inl i))) ∨ (j = l ∧ z = E.pt (S.vertex (.inr j))) := by
  let p := S.walk i j
  let q := S.walk k l
  obtain ⟨a, ha⟩ := mem_iUnion.mp h.1
  obtain ⟨b, hb⟩ := mem_iUnion.mp h.2
  have px (a : ℕ) : p.getVert a ∈ p.support := p.getVert_mem_support a
  have qx (b : ℕ) : q.getVert b ∈ q.support := q.getVert_mem_support b
  have edge₁ := p.adj_getVert_succ a.isLt
  have edge₂ := q.adj_getVert_succ b.isLt
  have one : ∀ x y, x ∈ p.support → x ∈ q.support → y ∈ p.support → y ∈ q.support → x = y := by
    intro x y hx hx' hy hy'
    rcases S.shared hne x hx hx' with ⟨ha, he⟩ | ⟨ha, he⟩ <;>
      rcases S.shared hne y hy hy' with ⟨hb, hf⟩ | ⟨hb, hf⟩
    · exact he.trans hf.symm
    · exact (hne (Prod.ext ha hb)).elim
    · exact (hne (Prod.ext hb ha)).elim
    · exact he.trans hf.symm
  have neq : s(p.getVert a.val, p.getVert (a.val + 1)) ≠ s(q.getVert b.val, q.getVert (b.val + 1)) := by
    intro he
    apply edge₁.ne
    rcases Sym2.eq_iff.mp he with ⟨he, he'⟩ | ⟨he, he'⟩
    · exact one _ _ (px _) (he ▸ qx _) (px _) (he' ▸ qx _)
    · exact one _ _ (px _) (he ▸ qx _) (px _) (he' ▸ qx _)
  obtain ⟨x, ⟨hpx, hqx⟩, rfl⟩ := E.inter _ trivial _ trivial _ trivial _ trivial edge₁ edge₂ neq ⟨ha, hb⟩
  have hm {u v x : V} (r : G.Walk u v) {a : ℕ}
      (hx : x ∈ ({r.getVert a, r.getVert (a + 1)} : Set V)) : x ∈ r.support :=
    hx.elim (fun he => he.symm ▸ r.getVert_mem_support _) (fun he => (mem_singleton_iff.mp he).symm ▸ r.getVert_mem_support _)
  exact (S.shared hne x (hm p hpx) (hm q hqx)).imp (fun ⟨he, h⟩ => ⟨he, congrArg E.pt h⟩)
    (fun ⟨he, h⟩ => ⟨he, congrArg E.pt h⟩)

include S in
/-- Suppress the degree-two vertices in an actual drawing of all nine
paths. The point and edge incidences come from the given embedding. -/
theorem complete_bipartite_planar (hG : IsPlanar G) :
    IsPlanar (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  obtain ⟨E⟩ := hG
  let pt (x : Fin 3 ⊕ Fin 3) := E.pt (S.vertex x)
  let line : (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → Set ℂ
    | .inl i, .inr j | .inr j, .inl i => S.line E i j
    | .inl _, .inl _ | .inr _, .inr _ => ∅
  have symm (x y : Fin 3 ⊕ Fin 3) : line x y = line y x := by cases x <;> cases y <;> rfl
  have edge (i j : Fin 3) : Surface.IsLineWithEnds (line (.inl i) (.inr j)) (pt (.inl i)) (pt (.inr j)) :=
    S.isLine E i j
  have meet {i j k l : Fin 3} (hne : s((Sum.inl i : Fin 3 ⊕ Fin 3), Sum.inr j) ≠ s(Sum.inl k, Sum.inr l)) :
      line (.inl i) (.inr j) ∩ line (.inl k) (.inr l) ⊆ pt '' ({.inl i, .inr j} ∩ {.inl k, .inr l}) := by
    intro z hz
    rcases S.lines_meet E (fun eq => hne (congrArg (fun p : Fin 3 × Fin 3 =>
      s((Sum.inl p.1 : Fin 3 ⊕ Fin 3), Sum.inr p.2)) eq)) hz with ⟨rfl, he⟩ | ⟨rfl, he⟩
    · exact ⟨.inl i, ⟨Or.inl rfl, Or.inl rfl⟩, he.symm⟩
    · exact ⟨.inr j, ⟨by simp, by simp⟩, he.symm⟩
  have inter (u v x y : Fin 3 ⊕ Fin 3)
      (h₁ : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v)
      (h₂ : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y)
      (hne : s(u, v) ≠ s(x, y)) : line u v ∩ line x y ⊆ pt '' ({u, v} ∩ {x, y}) := by
    have generic (i j : Fin 3) (x y : Fin 3 ⊕ Fin 3)
        (h : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y)
        (hn : s((Sum.inl i : Fin 3 ⊕ Fin 3), Sum.inr j) ≠ s(x, y)) :
        line (.inl i) (.inr j) ∩ line x y ⊆ pt '' ({.inl i, .inr j} ∩ {x, y}) := by
      cases x with
      | inl k =>
        cases y with
        | inl l => simp [completeBipartiteGraph] at h
        | inr l => exact meet hn
      | inr l =>
        cases y with
        | inl k =>
          rw [symm (.inr l) (.inl k), Set.pair_comm (Sum.inr l : Fin 3 ⊕ Fin 3) (Sum.inl k)]
          exact meet (by rwa [Sym2.eq_swap (a := (Sum.inl k : Fin 3 ⊕ Fin 3))])
        | inr k => simp [completeBipartiteGraph] at h
    cases u with
    | inl i =>
      cases v with
      | inl j => simp [completeBipartiteGraph] at h₁
      | inr j => exact generic i j x y h₂ hne
    | inr j =>
      cases v with
      | inl i =>
        rw [symm (.inr j) (.inl i), Set.pair_comm (Sum.inr j : Fin 3 ⊕ Fin 3) (Sum.inl i)]
        exact generic i j x y h₂ (by rwa [Sym2.eq_swap (a := (Sum.inl i : Fin 3 ⊕ Fin 3))])
      | inr i => simp [completeBipartiteGraph] at h₁
  refine ⟨{
    pt := pt
    line := line
    finite := toFinite _
    injOn := fun _ _ _ _ h => S.vertex.injective (E.injOn trivial trivial h)
    line_comm := symm
    isLine := ?_
    inter := fun u _ v _ x _ y _ h₁ h₂ h => inter u v x y h₁ h₂ h
    avoid := ?_ }⟩
  · intro u _ v _ h
    cases u with
    | inl i =>
      cases v with
      | inl j => simp [completeBipartiteGraph] at h
      | inr j => exact edge i j
    | inr j =>
      cases v with
      | inl i =>
        obtain ⟨f, h₀, h₁⟩ := edge i j
        exact ⟨unitInterval.symmHomeomorph.trans f, by simpa using h₁, by simpa using h₀⟩
      | inr i => simp [completeBipartiteGraph] at h
  · intro u _ v _ h w _ hw
    cases u with
    | inl i =>
      cases v with
      | inl j => simp [completeBipartiteGraph] at h
      | inr j => exact S.vertex_avoid E i j w hw
    | inr j =>
      cases v with
      | inl i => exact (S.vertex_avoid E i j w hw).symm
      | inr i => simp [completeBipartiteGraph] at h

include S in
theorem not_planar (euler : BipartiteEulerBound) : ¬ IsPlanar G := by
  intro h
  let K := completeBipartiteGraph (Fin 3) (Fin 3)
  have orderK : order (Fin 3 ⊕ Fin 3) = 6 := by
    rw [order, Nat.card_sum, Nat.card_fin]
  let f (p : Fin 3 × Fin 3) : Sym2 (Fin 3 ⊕ Fin 3) := s(.inl p.1, .inr p.2)
  have hinj : Function.Injective f := by
    intro p q h
    change s((Sum.inl p.1 : Fin 3 ⊕ Fin 3), Sum.inr p.2) = s(Sum.inl q.1, Sum.inr q.2) at h
    rcases Sym2.eq_iff.mp h with ⟨h₀, h₁⟩ | ⟨h₀, _⟩
    · exact Prod.ext (Sum.inl.inj h₀) (Sum.inr.inj h₁)
    · cases h₀
  have hedges : K.edgeSet = range f := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      constructor
      · intro he
        cases a <;> cases b
        · simp [K, completeBipartiteGraph] at he
        · exact ⟨(_, _), rfl⟩
        · exact ⟨(_, _), Sym2.eq_swap⟩
        · simp [K, completeBipartiteGraph] at he
      · rintro ⟨p, he⟩
        rw [← he]
        simp [f, K, completeBipartiteGraph]
  have card : edgeCount K = 9 := by
    rw [edgeCount, hedges, Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_fin]
  let col : (Fin 3 ⊕ Fin 3) → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  have color : K.Colorable 2 := by
    refine ⟨Coloring.mk col (fun {a b} h => ?_)⟩
    cases a <;> cases b
    · simp [K, completeBipartiteGraph] at h
    · change (0 : Fin 2) ≠ 1; decide
    · change (1 : Fin 2) ≠ 0; decide
    · simp [K, completeBipartiteGraph] at h
  have bad := euler K (by rw [orderK]; decide) (S.complete_bipartite_planar h) color
  rw [card, orderK] at bad
  omega


/-- Keep all nine paths when passing to the induced host that contains them. -/
def induceHost (A : Set V) (inside : ∀ i j, walkVertices (S.walk i j) ⊆ A) :
    K33Subdivision (G.induce A) := by
  let lift (x : Fin 3 ⊕ Fin 3) : A := ⟨S.vertex x, by
    cases x with
    | inl i => exact inside i 0 (S.walk i 0).start_mem_support
    | inr j => exact inside 0 j (S.walk 0 j).end_mem_support⟩
  let p (i j : Fin 3) : (G.induce A).Walk (lift (.inl i)) (lift (.inr j)) :=
    (S.walk i j).induce A (fun _ hx => inside i j hx)
  refine ⟨⟨lift, fun _ _ h => S.vertex.injective (congrArg Subtype.val h)⟩, p, ?_, ?_⟩
  · intro i j
    apply Walk.IsPath.of_map (f := (SimpleGraph.Embedding.induce A).toHom)
    change ((S.walk i j).induce A (fun _ hx => inside i j hx) |>.map
      (SimpleGraph.Embedding.induce A).toHom).IsPath
    rw [Walk.map_induce]
    exact S.isPath i j
  · intro i j k l h x hx hy
    have membership {i j : Fin 3} (h : x ∈ (p i j).support) :
        x.val ∈ (S.walk i j).support := by
      change x ∈ ((S.walk i j).induce A _).support at h
      rw [Walk.support_induce, List.mem_attachWith] at h
      exact h
    exact (S.shared h x.val (membership hx) (membership hy)).imp
      (fun ⟨eq, he⟩ => ⟨eq, Subtype.ext he⟩) (fun ⟨eq, he⟩ => ⟨eq, Subtype.ext he⟩)

end K33Subdivision

end Paper2
