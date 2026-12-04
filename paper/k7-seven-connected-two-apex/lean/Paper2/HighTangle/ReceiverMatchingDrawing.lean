module

public import GraphMinor.HP25.EdgeFaces
import GraphMinor.Surface.Lunes

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

variable {U V I : Type} {G : SimpleGraph U} {H : SimpleGraph V}

/-- Join two graphs on disjoint vertex sets by the matching specified by
the two embeddings of its index set. -/
def receiverMatchedSum (G : SimpleGraph U) (H : SimpleGraph V) (l : I ↪ U) (r : I ↪ V) :
    SimpleGraph (U ⊕ V) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr u, .inr v => H.Adj u v
    | .inl u, .inr v | .inr v, .inl u => ∃ i, l i = u ∧ r i = v
  symm := by
    constructor
    rintro (u | u) (v | v) e
    · exact G.adj_symm e
    · exact e
    · exact e
    · exact H.adj_symm e
  loopless := by
    constructor
    rintro (u | u) e
    · exact G.loopless.irrefl _ e
    · exact H.loopless.irrefl _ e

private def receiverMatchingPoint (d : PlaneEmbedding G univ) (e : PlaneEmbedding H univ) :
    U ⊕ V → ℂ := Sum.elim d.pt e.pt

private def receiverMatchingLine (d : PlaneEmbedding G univ) (e : PlaneEmbedding H univ) :
    U ⊕ V → U ⊕ V → Set ℂ
  | .inl u, .inl v => d.line u v
  | .inr u, .inr v => e.line u v
  | .inl u, .inr v | .inr v, .inl u => segment ℝ (d.pt u) (e.pt v)

private theorem receiverMatchingLine_comm (d : PlaneEmbedding G univ) (e : PlaneEmbedding H univ)
    (a b : U ⊕ V) : receiverMatchingLine d e a b = receiverMatchingLine d e b a := by
  rcases a with a | a <;> rcases b with b | b
  · exact d.line_comm _ _
  · rfl
  · rfl
  · exact e.line_comm _ _

private def orderedReceiverEdge : U ⊕ V → U ⊕ V → Prop
  | .inr _, .inl _ => False
  | _, _ => True

private theorem receiverEdge_cases {P : (U ⊕ V) → (U ⊕ V) → Prop}
    (rev : ∀ a b, P a b → P b a) (ordered : ∀ a b, orderedReceiverEdge a b → P a b) :
    ∀ a b, P a b := by
  rintro (a | a) (b | b)
  · exact ordered _ _ trivial
  · exact ordered _ _ trivial
  · exact rev _ _ (ordered _ _ trivial)
  · exact ordered _ _ trivial

set_option maxHeartbeats 800000 in
/-- Draw a matching between two existing plane drawings when its
straight segments meet those drawings just at the prescribed endpoints. -/
theorem receiver_matched_sum_drawing [Finite U] [Finite V]
    (d : PlaneEmbedding G univ) (e : PlaneEmbedding H univ)
    (l : I ↪ U) (r : I ↪ V) (apart : Disjoint d.U e.U)
    (leftOnly : ∀ i, segment ℝ (d.pt (l i)) (e.pt (r i)) ∩ d.U ⊆ {d.pt (l i)})
    (rightOnly : ∀ i, segment ℝ (d.pt (l i)) (e.pt (r i)) ∩ e.U ⊆ {e.pt (r i)})
    (apartSegments : Pairwise (fun i j => Disjoint
      (segment ℝ (d.pt (l i)) (e.pt (r i))) (segment ℝ (d.pt (l j)) (e.pt (r j))))) :
    ∃ D : PlaneEmbedding (receiverMatchedSum G H l r) univ,
      (∀ u, D.pt (Sum.inl u) = d.pt u) ∧ (∀ v, D.pt (Sum.inr v) = e.pt v) ∧
      (∀ u v, D.line (Sum.inl u) (Sum.inl v) = d.line u v) ∧
      (∀ u v, D.line (Sum.inr u) (Sum.inr v) = e.line u v) ∧
      (∀ u v, D.line (Sum.inl u) (Sum.inr v) = segment ℝ (d.pt u) (e.pt v)) ∧
      D.U ⊆ d.U ∪ e.U ∪ ⋃ i, segment ℝ (d.pt (l i)) (e.pt (r i)) := by
  let K := receiverMatchedSum G H l r
  let pt := receiverMatchingPoint d e
  let line := receiverMatchingLine d e
  have comm : ∀ a b : U ⊕ V, line a b = line b a := receiverMatchingLine_comm d e
  have ptLeft (u : U) : d.pt u ∈ d.U := d.pt_mem_U (mem_univ _)
  have ptRight (v : V) : e.pt v ∈ e.U := e.pt_mem_U (mem_univ _)
  have disjointPoints (u : U) (v : V) : d.pt u ≠ e.pt v :=
    fun he => disjoint_left.1 apart (ptLeft u) (he.symm ▸ ptRight v)
  have inj : Function.Injective pt := by
    rintro (a | a) (b | b) he
    · exact congrArg Sum.inl (d.injOn (mem_univ _) (mem_univ _) he)
    · exact (disjointPoints a b he).elim
    · exact (disjointPoints b a he.symm).elim
    · exact congrArg Sum.inr (e.injOn (mem_univ _) (mem_univ _) he)
  have avoid (a b : U ⊕ V) (h : K.Adj a b) (x : U ⊕ V) (hx : pt x ∈ line a b) :
      x ∈ ({a, b} : Set (U ⊕ V)) := by
    revert x
    revert a b
    apply receiverEdge_cases
    · intro a b ih h x hx
      rw [pair_comm b a]
      exact ih h.symm x (comm b a ▸ hx)
    · rintro (a | a) (b | b) ord h (x | x) hx
      · exact (d.avoid a (mem_univ _) b (mem_univ _) h x (mem_univ _) hx).imp
          (congrArg Sum.inl) (congrArg Sum.inl)
      · exact (disjoint_left.1 apart (d.line_subset_U (mem_univ _) (mem_univ _) h hx) (ptRight x)).elim
      · obtain ⟨i, ha, hb⟩ : ∃ i, l i = a ∧ r i = b := h
        subst a b
        exact Or.inl (congrArg Sum.inl (d.injOn (mem_univ _) (mem_univ _) (leftOnly i ⟨hx, ptLeft x⟩)))
      · obtain ⟨i, ha, hb⟩ : ∃ i, l i = a ∧ r i = b := h
        subst a b
        exact Or.inr (congrArg Sum.inr (e.injOn (mem_univ _) (mem_univ _) (rightOnly i ⟨hx, ptRight x⟩)))
      · exact ord.elim
      · exact ord.elim
      · exact (disjoint_left.1 apart (ptLeft x) (e.line_subset_U (mem_univ _) (mem_univ _) h hx)).elim
      · exact (e.avoid a (mem_univ _) b (mem_univ _) h x (mem_univ _) hx).imp
          (congrArg Sum.inr) (congrArg Sum.inr)
  have intersect (a b c f : U ⊕ V) (h : K.Adj a b) (g : K.Adj c f)
      (hne : s(a, b) ≠ s(c, f)) (z : ℂ) (hz : z ∈ line a b ∩ line c f) :
      z ∈ pt '' ({a, b} ∩ {c, f}) := by
    suffices core : ∀ a b c f, orderedReceiverEdge a b → orderedReceiverEdge c f → K.Adj a b →
        K.Adj c f → s(a, b) ≠ s(c, f) → ∀ z, z ∈ line a b ∩ line c f →
          z ∈ pt '' ({a, b} ∩ {c, f}) by
      have orderedFirst (a b : U ⊕ V) (hab : orderedReceiverEdge a b) :
          ∀ c f, K.Adj a b → K.Adj c f → s(a, b) ≠ s(c, f) →
          ∀ z, z ∈ line a b ∩ line c f → z ∈ pt '' ({a, b} ∩ {c, f}) := by
        apply receiverEdge_cases
        · intro c f ih h g hn z hz
          rw [pair_comm f c]
          exact ih h g.symm (fun he => hn (he.trans Sym2.eq_swap)) z
            ⟨hz.1, comm f c ▸ hz.2⟩
        · intro c f hcf
          exact core a b c f hab hcf
      have result : ∀ a b c f, K.Adj a b → K.Adj c f → s(a, b) ≠ s(c, f) →
          ∀ z, z ∈ line a b ∩ line c f → z ∈ pt '' ({a, b} ∩ {c, f}) := by
        apply receiverEdge_cases
        · intro a b ih c f h g hn z hz
          rw [pair_comm b a]
          exact ih c f h.symm g (fun he => hn (Sym2.eq_swap.trans he)) z
            ⟨comm b a ▸ hz.1, hz.2⟩
        · exact orderedFirst
      exact result a b c f h g hne z hz
    have leftRight (a b : U) (c f : V) (h : G.Adj a b) (g : H.Adj c f)
        (z : ℂ) (hz : z ∈ d.line a b ∩ e.line c f) : False :=
      disjoint_left.1 apart (d.line_subset_U (mem_univ _) (mem_univ _) h hz.1)
        (e.line_subset_U (mem_univ _) (mem_univ _) g hz.2)
    have leftBridge (a b : U) (i : I) (h : G.Adj a b) (z : ℂ)
        (hz : z ∈ d.line a b ∩ segment ℝ (d.pt (l i)) (e.pt (r i))) :
        z ∈ pt '' ({Sum.inl a, Sum.inl b} ∩ {Sum.inl (l i), Sum.inr (r i)}) := by
      have he : z = d.pt (l i) := leftOnly i ⟨hz.2, d.line_subset_U (mem_univ _) (mem_univ _) h hz.1⟩
      have hv := d.avoid a (mem_univ _) b (mem_univ _) h (l i) (mem_univ _) (he ▸ hz.1)
      exact ⟨Sum.inl (l i), ⟨hv.imp (congrArg Sum.inl) (congrArg Sum.inl), Or.inl rfl⟩, he.symm⟩
    have rightBridge (a b : V) (i : I) (h : H.Adj a b) (z : ℂ)
        (hz : z ∈ e.line a b ∩ segment ℝ (d.pt (l i)) (e.pt (r i))) :
        z ∈ pt '' ({Sum.inr a, Sum.inr b} ∩ {Sum.inl (l i), Sum.inr (r i)}) := by
      have he : z = e.pt (r i) := rightOnly i ⟨hz.2, e.line_subset_U (mem_univ _) (mem_univ _) h hz.1⟩
      have hv := e.avoid a (mem_univ _) b (mem_univ _) h (r i) (mem_univ _) (he ▸ hz.1)
      exact ⟨Sum.inr (r i), ⟨hv.imp (congrArg Sum.inr) (congrArg Sum.inr), Or.inr rfl⟩, he.symm⟩
    rintro (a | a) (b | b) (c | c) (f | f) o₁ o₂ h g hn z hz
    all_goals try exact o₁.elim
    all_goals try exact o₂.elim
    · obtain ⟨w, ⟨h₁, h₂⟩, hw⟩ := d.inter a (mem_univ _) b (mem_univ _) c (mem_univ _) f (mem_univ _)
        h g (fun eq => hn (congrArg (Sym2.map (Sum.inl : U → U ⊕ V)) eq)) hz
      exact ⟨Sum.inl w, ⟨h₁.imp (congrArg Sum.inl) (congrArg Sum.inl),
        h₂.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩, hw⟩
    · obtain ⟨i, ha, hb⟩ : ∃ i, l i = c ∧ r i = f := g
      subst c f
      exact leftBridge a b i h z hz
    · exact (leftRight a b c f h g z hz).elim
    · obtain ⟨i, ha, hb⟩ : ∃ i, l i = a ∧ r i = b := h
      subst a b
      rw [inter_comm]
      exact leftBridge c f i g z ⟨hz.2, hz.1⟩
    · obtain ⟨i, ha, hb⟩ : ∃ i, l i = a ∧ r i = b := h
      obtain ⟨j, hc, hf⟩ : ∃ j, l j = c ∧ r j = f := g
      subst a b c f
      have hij : i ≠ j := fun he => hn (he ▸ rfl)
      exact (disjoint_left.1 (apartSegments hij) hz.1 hz.2).elim
    · obtain ⟨i, ha, hb⟩ : ∃ i, l i = a ∧ r i = b := h
      subst a b
      rw [inter_comm]
      exact rightBridge c f i g z ⟨hz.2, hz.1⟩
    · exact (leftRight c f a b g h z ⟨hz.2, hz.1⟩).elim
    · obtain ⟨i, ha, hb⟩ : ∃ i, l i = c ∧ r i = f := g
      subst c f
      exact rightBridge a b i h z hz
    · obtain ⟨w, ⟨h₁, h₂⟩, hw⟩ := e.inter a (mem_univ _) b (mem_univ _) c (mem_univ _) f (mem_univ _)
        h g (fun eq => hn (congrArg (Sym2.map (Sum.inr : V → U ⊕ V)) eq)) hz
      exact ⟨Sum.inr w, ⟨h₁.imp (congrArg Sum.inr) (congrArg Sum.inr),
        h₂.imp (congrArg Sum.inr) (congrArg Sum.inr)⟩, hw⟩
  let D : PlaneEmbedding K univ :=
    { pt := pt
      line := line
      finite := Set.toFinite _
      injOn := inj.injOn
      line_comm := comm
      isLine := by
        rintro (a | a) _ (b | b) _ h
        · exact d.isLine a (mem_univ _) b (mem_univ _) h
        · exact isLineWithEnds_segment (disjointPoints a b)
        · simpa only [pt, receiverMatchingPoint, Sum.elim_inr, Sum.elim_inl, line, receiverMatchingLine,
            segment_symm ℝ (e.pt a) (d.pt b)] using isLineWithEnds_segment (disjointPoints b a).symm
        · exact e.isLine a (mem_univ _) b (mem_univ _) h
      inter := fun a _ b _ c _ f _ h g hn z hz => intersect a b c f h g hn z hz
      avoid := fun a _ b _ h x _ hx => avoid a b h x hx }
  refine ⟨D, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  rintro z (⟨u | v, _, rfl⟩ | h)
  · exact Or.inl (Or.inl (ptLeft u))
  · exact Or.inl (Or.inr (ptRight v))
  obtain ⟨u, _, h⟩ := mem_iUnion₂.1 h
  obtain ⟨v, _, h⟩ := mem_iUnion₂.1 h
  obtain ⟨adj, hz⟩ := mem_iUnion.1 h
  rcases u with u | u <;> rcases v with v | v
  · exact Or.inl (Or.inl (d.line_subset_U (mem_univ _) (mem_univ _) adj hz))
  · obtain ⟨i, rfl, rfl⟩ : ∃ i, l i = u ∧ r i = v := adj
    exact Or.inr (mem_iUnion.2 ⟨i, hz⟩)
  · obtain ⟨i, rfl, rfl⟩ : ∃ i, l i = v ∧ r i = u := adj
    exact Or.inr (mem_iUnion.2 ⟨i, hz⟩)
  · exact Or.inl (Or.inr (e.line_subset_U (mem_univ _) (mem_univ _) adj hz))

end Paper2.HighTangle
