module

public import Paper2.HighTangle.MixedSupportEdgeFamily
public import Paper2.HighTangle.MixedSupportTriangles
public import Paper2.HighTangle.AnnulusQuotient

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 Set SimpleGraph

variable {V W : Type} {G : SimpleGraph V}

/-- With singleton or pair fibres and no edges between distinct pair
fibres, every redundant edge representative belongs to a facial triangle
whose other edges are kept. Deleting those representatives preserves all
support incidences and gives exactly one edge per quotient edge. -/
theorem delete_parallel_support_representatives [Finite V]
    (d : PlaneEmbedding G univ) (hc : IsKConnected 3 G) (hi : NoNontrivialThreeCut G)
    (p : V → W)
    (hSmall : ∀ x, (p ⁻¹' ({x} : Set W)).ncard ≤ 2)
    (hConn : ∀ x, (G.induce (p ⁻¹' ({x} : Set W))).Connected)
    (hReg : ∀ a, (p ⁻¹' ({p a} : Set W)).ncard = 2 → ∀ x, G.Adj a x → degree G x ≠ 3)
    (hCross : ∀ a b, G.Adj a b → p a ≠ p b →
      (p ⁻¹' ({p a} : Set W)).ncard = 1 ∨ (p ⁻¹' ({p b} : Set W)).ncard = 1) :
    ∃ D : Finset (Sym2 V), ∃ b : PlaneEmbedding (G.deleteEdges (D : Set (Sym2 V))) univ,
      let H := G.deleteEdges (D : Set (Sym2 V))
      quotientGraph H p = quotientGraph G p ∧
      (∀ x, (H.induce (p ⁻¹' ({x} : Set W))).Connected) ∧
      (∀ a b c d', H.Adj a b → H.Adj c d' → p a ≠ p b →
        p a = p c → p b = p d' → a = c ∧ b = d') ∧
      ∀ q ∈ b.faces, ∃ r ∈ d.faces, ∀ x,
        (∃ v, p v = x ∧ b.pt v ∈ frontier q) ↔ (∃ v, p v = x ∧ d.pt v ∈ frontier r) := by
  classical
  let Q := quotientGraph G p
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have repExists (e : Q.edgeSet) : ∃ f ∈ G.edgeSet, Sym2.map p f = e.val := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨_, x, y, hx, hy, e⟩ := Q.mem_edgeSet.1 he
      exact ⟨s(x, y), e, by rw [Sym2.map_mk, hx, hy]⟩
  choose rep hrep hrepEq using repExists
  let D := G.edgeFinset.filter (fun e => Sym2.map p e ∈ Q.edgeSet ∧ e ∉ range rep)
  let H := G.deleteEdges (D : Set (Sym2 V))
  have align {a b : V} (h : s(p a, p b) ∈ Q.edgeSet) :
      ∃ c d', G.Adj c d' ∧ p c = p a ∧ p d' = p b ∧ rep ⟨s(p a, p b), h⟩ = s(c, d') := by
    let e : Q.edgeSet := ⟨s(p a, p b), h⟩
    have hpair : ∃ c d', rep e = s(c, d') := by
      induction rep e using Sym2.inductionOn with
      | _ c d' => exact ⟨c, d', rfl⟩
    obtain ⟨c, d', he⟩ := hpair
    have hproj : s(p c, p d') = s(p a, p b) := by
      have hh := hrepEq e
      rw [he, Sym2.map_mk] at hh
      exact hh
    have hcd : G.Adj c d' := G.mem_edgeSet.1 (he ▸ hrep e)
    rcases Sym2.eq_iff.1 hproj with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · exact ⟨c, d', hcd, hc, hd, he⟩
    · exact ⟨d', c, hcd.symm, hd, hc, he.trans Sym2.eq_swap⟩
  have singleton {a b : V} (h : (p ⁻¹' ({p a} : Set W)).ncard = 1) (he : p b = p a) : a = b :=
    (ncard_le_one_iff (toFinite (p ⁻¹' ({p a} : Set W)))).1 h.le rfl he
  have pair {a c : V} (hne : a ≠ c) (h : p c = p a) :
      (p ⁻¹' ({p a} : Set W)).ncard = 2 ∧ G.Adj a c := by
    let X := p ⁻¹' ({p a} : Set W)
    have hsub : ({a, c} : Set V) ⊆ X := by
      rintro _ (rfl | rfl)
      · exact rfl
      · exact h
    have hl : 2 ≤ X.ncard := by rw [← ncard_pair hne]; exact ncard_le_ncard hsub
    have hu : X.ncard ≤ 2 := hSmall (p a)
    have hx : ({a, c} : Set V) = X := eq_of_subset_of_ncard_le hsub (by rw [ncard_pair hne]; exact hu)
    let a' : X := ⟨a, rfl⟩
    let c' : X := ⟨c, h⟩
    let _ : Nontrivial X := ⟨a', c', fun he => hne (congrArg Subtype.val he)⟩
    obtain ⟨v, e⟩ := (hConn (p a)).preconnected.exists_adj_of_nontrivial a'
    have hv' : v.val ∈ ({a, c} : Set V) := hx.symm ▸ v.2
    refine ⟨le_antisymm hu hl, ?_⟩
    have e' : G.Adj a v.val := e
    rcases hv' with hva | hvc
    · exact (e'.ne hva.symm).elim
    · exact hvc ▸ e'
  have witnesses (e : Sym2 V) (he : e ∈ D) :
      ∃ a b c : V, e = s(a, b) ∧ IsTriangleOn G univ a b c ∧ s(a, c) ∉ D ∧ s(b, c) ∉ D ∧
        (∀ i, (some (p c) : Option W) = some i → some (p a) = some i ∨ some (p b) = some i) ∧
        ∃ T ∈ d.faces, frontier T = d.cycleImage [a, b, c] := by
    have go (a b c : V) (eab : G.Adj a b) (ecb : G.Adj c b) (heq : p c = p a)
        (hs : s(c, b) ∈ range rep) (ha : s(a, b) ∉ range rep)
        (he' : e = s(a, b)) :
        ∃ a b c : V, e = s(a, b) ∧ IsTriangleOn G univ a b c ∧ s(a, c) ∉ D ∧ s(b, c) ∉ D ∧
          (∀ i, (some (p c) : Option W) = some i → some (p a) = some i ∨ some (p b) = some i) ∧
          ∃ T ∈ d.faces, frontier T = d.cycleImage [a, b, c] := by
      have han : a ≠ c := fun he => ha (he.symm ▸ hs)
      obtain ⟨hh, eac⟩ := pair han heq
      refine ⟨a, b, c, he', ⟨mem_univ _, mem_univ _, mem_univ _, eab, ecb.symm, eac⟩, ?_, ?_,
        fun i hi => Or.inl (heq ▸ hi), triangle_facial_of_no_degree_three_neighbour d hc hi eab ecb.symm eac
          (hReg a hh)⟩
      · intro h
        have hq := (Finset.mem_filter.1 h).2.1
        have hq' : Q.Adj (p a) (p c) := by simpa only [Sym2.map_mk] using Q.mem_edgeSet.1 hq
        exact hq'.ne heq.symm
      · intro h
        exact (Finset.mem_filter.1 h).2.2 (Sym2.eq_swap ▸ hs)
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨e, hproj, hdel⟩ := Finset.mem_filter.1 he
      have eab : G.Adj a b := G.mem_edgeSet.1 (G.mem_edgeFinset.1 e)
      have hmap : s(p a, p b) ∈ Q.edgeSet := hproj
      have hneq : p a ≠ p b := (Q.mem_edgeSet.1 hmap).ne
      obtain ⟨c, d', ecd, ha, hb, hr⟩ := align hmap
      rcases hCross a b eab hneq with h | h
      · have hca := (singleton h ha).symm
        subst c
        refine go b a d' eab.symm ecd.symm hb ?_ ?_ Sym2.eq_swap
        · exact ⟨_, hr.trans Sym2.eq_swap⟩
        · exact fun h => hdel (Sym2.eq_swap ▸ h)
      · have hdb := (singleton h hb).symm
        subst d'
        exact go a b c eab ecd ha ⟨_, hr⟩ hdel rfl
  obtain ⟨b, _, hFaces⟩ := delete_facial_edge_family_preserves_supports d (some ∘ p) D witnesses
  have internal (a b' : V) (h : p a = p b') : s(a, b') ∉ D := by
    intro he
    have hq : Q.Adj (p a) (p b') := Q.mem_edgeSet.1 (Finset.mem_filter.1 he).2.1
    exact hq.ne h
  have keepRep (e : Q.edgeSet) : rep e ∉ D := fun he => (Finset.mem_filter.1 he).2.2 (mem_range_self e)
  have oneRep (e : H.edgeSet) (h : Sym2.map p e.val ∈ Q.edgeSet) : e.val = rep ⟨Sym2.map p e.val, h⟩ := by
    have he : e.val ∉ D := by
      obtain ⟨e, he⟩ := e
      induction e using Sym2.inductionOn with
      | _ a b' => exact (SimpleGraph.deleteEdges_adj.1 (H.mem_edgeSet.1 he)).2
    have hg : e.val ∈ G.edgeFinset := G.mem_edgeFinset.2 ((H.edgeSet_mono (G.deleteEdges_le _)) e.2)
    have hmem : e.val ∈ range rep := by
      by_contra hn
      exact he (Finset.mem_filter.2 ⟨hg, h, hn⟩)
    obtain ⟨j, hj⟩ := hmem
    have hj' : j = ⟨Sym2.map p e.val, h⟩ := Subtype.ext ((hrepEq j).symm.trans (congrArg (Sym2.map p) hj))
    exact hj.symm.trans (congrArg rep hj')
  refine ⟨D, b, ?_, ?_, ?_, ?_⟩
  · ext u v
    constructor
    · rintro ⟨hn, a, b, ha, hb, e⟩
      exact ⟨hn, a, b, ha, hb, G.deleteEdges_le _ e⟩
    · intro he
      let e : Q.edgeSet := ⟨s(u, v), he⟩
      obtain ⟨s, t, hst⟩ : ∃ s t, rep e = s(s, t) := by
        induction rep e using Sym2.inductionOn with
        | _ s t => exact ⟨s, t, rfl⟩
      have he' : H.Adj s t := SimpleGraph.deleteEdges_adj.2 ⟨G.mem_edgeSet.1 (hst ▸ hrep e), hst ▸ keepRep e⟩
      have hs : s(p s, p t) = s(u, v) := by
        have h := hrepEq e
        rw [hst, Sym2.map_mk] at h
        exact h
      rcases Sym2.eq_iff.1 hs with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact ⟨he.ne, s, t, hs, ht, he'⟩
      · exact ⟨he.ne, t, s, ht, hs, he'.symm⟩
  · intro j
    have heq : H.induce (p ⁻¹' ({j} : Set W)) = G.induce (p ⁻¹' ({j} : Set W)) := by
      ext a b'
      exact ⟨fun h => G.deleteEdges_le _ h, fun e => SimpleGraph.deleteEdges_adj.2
        ⟨e, internal a.val b'.val (a.2.trans b'.2.symm)⟩⟩
    exact heq.symm ▸ hConn j
  · intro a b' c d' e e' hn ha hb
    let e₁ : H.edgeSet := ⟨s(a, b'), e⟩
    let e₂ : H.edgeSet := ⟨s(c, d'), e'⟩
    have h₁ : Sym2.map p e₁.val ∈ Q.edgeSet := ⟨hn, a, b', rfl, rfl, G.deleteEdges_le _ e⟩
    have hp : Sym2.map p e₁.val = Sym2.map p e₂.val := by
      change s(p a, p b') = s(p c, p d')
      rw [ha, hb]
    have h₂ : Sym2.map p e₂.val ∈ Q.edgeSet := hp ▸ h₁
    have heq : s(a, b') = s(c, d') := (oneRep e₁ h₁).trans
      ((congrArg rep (Subtype.ext hp)).trans (oneRep e₂ h₂).symm)
    rcases Sym2.eq_iff.1 heq with h | ⟨h, _⟩
    · exact h
    · exact (hn ((congrArg p h).trans hb.symm)).elim
  · intro q hq
    obtain ⟨r, hr, hh⟩ := hFaces q hq
    exact ⟨r, hr, fun x => by simpa only [Function.comp_apply, Option.some.injEq] using hh x⟩

end Paper2.HighTangle
