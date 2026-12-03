module

public import Paper2.CylindricalPortion

/-! Glue plane drawings whose intersections consist only of shared vertices. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V I : Type} {G : SimpleGraph V}

/-- Plane drawings of subgraphs with common vertex coordinates. Two
distinct pieces intersect only at those common vertex points. -/
structure PlanePartUnion (part : I → G.Subgraph) where
  drawing : ∀ i, HP25.PlaneEmbedding (part i).spanningCoe (part i).verts
  agreed : ∀ i j x, x ∈ (part i).verts → x ∈ (part j).verts → (drawing i).pt x = (drawing j).pt x
  shared : ∀ i j, i ≠ j → ∀ z ∈ (drawing i).U, z ∈ (drawing j).U →
    ∃ x, x ∈ (part i).verts ∧ x ∈ (part j).verts ∧ (drawing i).pt x = z ∧ (drawing j).pt x = z

namespace PlanePartUnion

variable {part : I → G.Subgraph} (D : PlanePartUnion part)

open Classical in
noncomputable def partedPoint (x : V) : ℂ :=
  if h : ∃ i, x ∈ (part i).verts then (D.drawing h.choose).pt x else 0

theorem partedPoint_eq {i : I} {x : V} (hx : x ∈ (part i).verts) :
    D.partedPoint x = (D.drawing i).pt x := by
  classical
  let h : ∃ j, x ∈ (part j).verts := ⟨i, hx⟩
  unfold partedPoint
  rw [dite_eq_left h]
  exact D.agreed _ _ _ h.choose_spec hx

open Classical in
noncomputable def edgeOwner (part : I → G.Subgraph) (e : Sym2 V) : Option I :=
  if h : ∃ i, e ∈ (part i).edgeSet then some h.choose else none

noncomputable def partedLine (u v : V) : Set ℂ :=
  match edgeOwner part s(u, v) with
  | none => ∅
  | some i => (D.drawing i).line u v

private theorem partedLine_has_owner {u v : V} (h : (⨆ i, part i).Adj u v) :
    ∃ i, (part i).Adj u v ∧ D.partedLine u v = (D.drawing i).line u v := by
  classical
  obtain ⟨i, hi⟩ := Subgraph.iSup_adj.mp h
  have hE : ∃ i, s(u, v) ∈ (part i).edgeSet := ⟨i, Subgraph.mem_edgeSet.mpr hi⟩
  refine ⟨hE.choose, Subgraph.mem_edgeSet.mp hE.choose_spec, ?_⟩
  unfold partedLine edgeOwner
  rw [dite_eq_left hE]

private theorem partedLine_comm (u v : V) : D.partedLine u v = D.partedLine v u := by
  unfold partedLine
  rw [Sym2.eq_swap]
  cases edgeOwner part s(v, u) with
  | none => rfl
  | some i => exact (D.drawing i).line_comm u v

private theorem local_point {i : I} {u : V} (hu : u ∈ (part i).verts) :
    (D.drawing i).pt u ∈ (D.drawing i).U :=
  Or.inl ⟨u, hu, rfl⟩

private theorem local_line {i : I} {u v : V} (h : (part i).Adj u v) :
    (D.drawing i).line u v ⊆ (D.drawing i).U := by
  intro z hz
  exact Or.inr (mem_iUnion₂.mpr ⟨u, h.fst_mem, mem_iUnion₂.mpr ⟨v, h.snd_mem, mem_iUnion.mpr ⟨h, hz⟩⟩⟩)

/-- The common drawing of the union. An edge in two of the input
subgraphs uses the drawing of one owner, consistently for both orientations. -/
noncomputable def embedding [Finite V] :
    HP25.PlaneEmbedding (⨆ i, part i).spanningCoe (⨆ i, part i).verts where
  pt := D.partedPoint
  line := D.partedLine
  finite := Set.toFinite _
  injOn := by
    intro u hu v hv he
    obtain ⟨i, hi⟩ : ∃ i, u ∈ (part i).verts := by simpa using hu
    obtain ⟨j, hj⟩ : ∃ j, v ∈ (part j).verts := by simpa using hv
    rw [D.partedPoint_eq hi, D.partedPoint_eq hj] at he
    by_cases hij : i = j
    · subst j
      exact (D.drawing i).injOn hi hj he
    · obtain ⟨x, hxi, hxj, ei, ej⟩ := D.shared i j hij _ (D.local_point hi)
        (he.symm ▸ D.local_point hj)
      exact ((D.drawing i).injOn hxi hi ei).symm.trans
        ((D.drawing j).injOn hxj hj (ej.trans he))
  line_comm := by exact D.partedLine_comm
  isLine := by
    intro u _ v _ he
    obtain ⟨i, hi, hs⟩ := D.partedLine_has_owner he
    rw [hs, D.partedPoint_eq hi.fst_mem, D.partedPoint_eq hi.snd_mem]
    exact (D.drawing i).isLine u hi.fst_mem v hi.snd_mem hi
  inter := by
    intro u _ v _ w _ x _ ha hb hne z hz
    obtain ⟨i, hi, hline⟩ := D.partedLine_has_owner ha
    obtain ⟨j, hj, hline'⟩ := D.partedLine_has_owner hb
    change z ∈ D.partedLine u v ∩ D.partedLine w x at hz
    rw [hline, hline'] at hz
    by_cases hij : i = j
    · subst j
      obtain ⟨y, hy, he⟩ :=
        (D.drawing i).inter u hi.fst_mem v hi.snd_mem w hj.fst_mem x hj.snd_mem hi hj hne hz
      have hyi : y ∈ (part i).verts := by
        rcases hy.1 with rfl | he
        · exact hi.fst_mem
        · obtain rfl := Set.mem_singleton_iff.mp he
          exact hi.snd_mem
      exact ⟨y, hy, (D.partedPoint_eq hyi).trans he⟩
    · obtain ⟨y, hi', hj', e₁, e₂⟩ := D.shared i j hij z (D.local_line hi hz.1) (D.local_line hj hz.2)
      exact ⟨y, ⟨(D.drawing i).avoid u hi.fst_mem v hi.snd_mem hi y hi' (e₁.symm ▸ hz.1),
        (D.drawing j).avoid w hj.fst_mem x hj.snd_mem hj y hj' (e₂.symm ▸ hz.2)⟩,
        (D.partedPoint_eq hi').trans e₁⟩
  avoid := by
    intro u _ v _ he x hx hz
    obtain ⟨i, hi, hline⟩ := D.partedLine_has_owner he
    obtain ⟨j, hj⟩ : ∃ j, x ∈ (part j).verts := by simpa using hx
    change D.partedPoint x ∈ D.partedLine u v at hz
    rw [hline, D.partedPoint_eq hj] at hz
    by_cases hij : i = j
    · subst j
      exact (D.drawing i).avoid u hi.fst_mem v hi.snd_mem hi x hj hz
    · obtain ⟨y, hyi, hyj, ei, ej⟩ :=
        D.shared i j hij _ (D.local_line hi hz) (D.local_point hj)
      have h := (D.drawing i).avoid u hi.fst_mem v hi.snd_mem hi y hyi (ei.symm ▸ hz)
      exact (D.drawing j).injOn hyj hj ej ▸ h

theorem embedding_pt_eq [Finite V] {i : I} {x : V} (hx : x ∈ (part i).verts) :
    D.embedding.pt x = (D.drawing i).pt x := D.partedPoint_eq hx

theorem embedding_line_of_unique_owner [Finite V] {i : I} {u v : V} (h : (part i).Adj u v)
    (unique : ∀ j, (part j).Adj u v → j = i) :
    D.embedding.line u v = (D.drawing i).line u v := by
  obtain ⟨j, hj, he⟩ := D.partedLine_has_owner (Subgraph.iSup_adj.2 ⟨i, h⟩)
  exact unique j hj ▸ he

theorem embedding_support_subset [Finite V] : D.embedding.U ⊆ ⋃ i, (D.drawing i).U := by
  rintro z (⟨x, hx, rfl⟩ | hz)
  · rw [Subgraph.verts_iSup] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [D.embedding_pt_eq hi]
    exact mem_iUnion.2 ⟨i, D.local_point hi⟩
  · obtain ⟨u, _, v, _, h, hz⟩ := by simpa only [Set.mem_iUnion] using hz
    obtain ⟨i, hi, he⟩ := D.partedLine_has_owner h
    exact mem_iUnion.2 ⟨i, D.local_line hi (he ▸ hz)⟩

end PlanePartUnion
end Paper2
