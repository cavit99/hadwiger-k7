module

public import Paper2.ExtBridges.PanelDrawings
public import Paper2.ExtBridges.RailPanels
import GraphMinor.HP25.Embedding

public section

namespace Paper2.ExtBridges

open GraphMinor.HP25 Set SimpleGraph

variable {V I : Type} {G : SimpleGraph V}

/-- The vertices and edges of a drawing retained on both vertex sets. -/
@[expose] def sharedDrawing {A B : Set V} (E : PlaneEmbedding G A) : Set ℂ :=
  E.pt '' (A ∩ B) ∪ ⋃ u ∈ A ∩ B, ⋃ v ∈ A ∩ B, ⋃ (_ : G.Adj u v), E.line u v

/-- Glue plane embeddings when every edge is covered and pairwise overlap
of drawn sets lies on the common vertices and edges. This applies to a
path or cycle of panels once their boundary arcs agree. -/
theorem glue_panel_embeddings [Finite V] (A : I → Set V) (E : ∀ i, PlaneEmbedding G (A i))
    (cover : ∀ u ∈ ⋃ i, A i, ∀ v ∈ ⋃ i, A i, G.Adj u v → ∃ i, u ∈ A i ∧ v ∈ A i)
    (point : ∀ i j, ∀ u ∈ A i ∩ A j, (E i).pt u = (E j).pt u)
    (edge : ∀ i j, ∀ u ∈ A i ∩ A j, ∀ v ∈ A i ∩ A j, G.Adj u v →
      (E i).line u v = (E j).line u v)
    (overlap : ∀ i j, (E i).U ∩ (E j).U ⊆ sharedDrawing (B := A j) (E i)) :
    ∃ F : PlaneEmbedding G (⋃ i, A i), F.U = ⋃ i, (E i).U ∧
      (∀ i, ∀ u ∈ A i, F.pt u = (E i).pt u) ∧
      ∀ i, ∀ u ∈ A i, ∀ v ∈ A i, G.Adj u v → F.line u v = (E i).line u v := by
  classical
  let W := ⋃ i, A i
  let pt (u : V) : ℂ :=
    if h : ∃ i, u ∈ A i then (E h.choose).pt u else 0
  let L (u v : V) : Set ℂ :=
    if G.Adj u v then
      if h : ∃ i, u ∈ A i ∧ v ∈ A i then (E h.choose).line u v else ∅
    else ∅
  have eqPt (i : I) {u : V} (hu : u ∈ A i) : pt u = (E i).pt u := by
    have h : ∃ j, u ∈ A j := ⟨i, hu⟩
    simp only [pt, dite_eq_left h]
    exact point _ _ _ ⟨h.choose_spec, hu⟩
  have eqLine (i : I) {u v : V} (hu : u ∈ A i) (hv : v ∈ A i) (e : G.Adj u v) :
      L u v = (E i).line u v := by
    have h : ∃ j, u ∈ A j ∧ v ∈ A j := ⟨i, hu, hv⟩
    simp only [L, ite_eq_left e, dite_eq_left h]
    exact edge _ _ _ ⟨h.choose_spec.1, hu⟩ _ ⟨h.choose_spec.2, hv⟩ e
  have lineSymm (u v : V) : L u v = L v u := by
    by_cases e : G.Adj u v
    · by_cases h : ∃ i, u ∈ A i ∧ v ∈ A i
      · obtain ⟨i, hu, hv⟩ := h
        rw [eqLine i hu hv e, eqLine i hv hu e.symm, (E i).line_comm]
      · have h' : ¬ ∃ i, v ∈ A i ∧ u ∈ A i := fun h' => h (h'.imp (fun _ hA => hA.symm))
        simp [L, h, h']
    · have e' : ¬ G.Adj v u := fun h => e h.symm
      simp [L, e, e']
  have crossPt (i j : I) {u v : V} (hu : u ∈ A i) (hv : v ∈ A j)
      (h : (E i).pt u = (E j).pt v) : u = v := by
    have hz := overlap i j ⟨(E i).pt_mem_U hu, h.symm ▸ (E j).pt_mem_U hv⟩
    have shared {w : V} (hw : w ∈ A i ∩ A j) (he : (E i).pt w = (E i).pt u) : u = v :=
      ((E i).injOn hw.1 hu he).symm.trans
        ((E j).injOn hw.2 hv ((point i j w hw).symm.trans (he.trans h)))
    rcases hz with ⟨w, hw, he⟩ | hz
    · exact shared hw he
    · simp only [mem_iUnion] at hz
      obtain ⟨x, hx, y, hy, hxy, hz⟩ := hz
      rcases (E i).avoid x hx.1 y hy.1 hxy u hu hz with rfl | rfl
      · exact shared hx rfl
      · exact shared hy rfl
  have crossAvoid (i j : I) {u v w : V} (hu : u ∈ A i) (hv : v ∈ A i) (hw : w ∈ A j)
      (e : G.Adj u v) (h : (E j).pt w ∈ (E i).line u v) : w = u ∨ w = v := by
    have hz := overlap i j ⟨(E i).line_subset_U hu hv e h, (E j).pt_mem_U hw⟩
    rcases hz with ⟨r, hr, he⟩ | hz
    · have hrw := (E j).injOn hr.2 hw ((point i j r hr).symm.trans he)
      exact hrw ▸ (E i).avoid u hu v hv e r hr.1 (he ▸ h)
    · simp only [mem_iUnion] at hz
      obtain ⟨x, hx, y, hy, hxy, hz⟩ := hz
      rw [edge i j x hx y hy hxy] at hz
      rcases (E j).avoid x hx.2 y hy.2 hxy w hw hz with he | he
      · rw [he] at h ⊢
        exact (E i).avoid u hu v hv e x hx.1 ((point i j x hx).symm ▸ h)
      · rw [he] at h ⊢
        exact (E i).avoid u hu v hv e y hy.1 ((point i j y hy).symm ▸ h)
  let F : PlaneEmbedding G W := {
    pt := pt
    line := L
    finite := toFinite _
    injOn := by
      intro u hu v hv he
      obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      obtain ⟨j, hj⟩ := mem_iUnion.mp hv
      exact crossPt i j hi hj ((eqPt i hi).symm.trans (he.trans (eqPt j hj)))
    line_comm := lineSymm
    isLine := by
      intro u hu v hv e
      obtain ⟨i, hi, hi'⟩ := cover u hu v hv e
      rw [eqLine i hi hi' e, eqPt i hi, eqPt i hi']
      exact (E i).isLine u hi v hi' e
    inter := by
      rintro u hu v hv a ha b hb e e' hne z ⟨h₁, h₂⟩
      obtain ⟨i, hui, hvi⟩ := cover u hu v hv e
      obtain ⟨j, haj, hbj⟩ := cover a ha b hb e'
      rw [eqLine i hui hvi e] at h₁
      rw [eqLine j haj hbj e'] at h₂
      have hU := overlap i j ⟨(E i).line_subset_U hui hvi e h₁, (E j).line_subset_U haj hbj e' h₂⟩
      have atShared {w : V} (hw : w ∈ A i ∩ A j) (he : (E i).pt w = z) :
          z ∈ pt '' ({u, v} ∩ {a, b}) := by
        have hfirst := (E i).avoid u hui v hvi e w hw.1 (he ▸ h₁)
        have hlast := (E j).avoid a haj b hbj e' w hw.2 ((he.symm.trans (point i j w hw)) ▸ h₂)
        exact ⟨w, ⟨hfirst, hlast⟩, (eqPt i hw.1).trans he⟩
      rcases hU with ⟨w, hw, he⟩ | hU
      · exact atShared hw he
      · simp only [mem_iUnion] at hU
        obtain ⟨x, hx, y, hy, hxy, hz⟩ := hU
        by_cases hEq : s(u, v) = s(x, y)
        · have huv : u ∈ A i ∩ A j ∧ v ∈ A i ∩ A j := by
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hx, hy⟩
            · exact ⟨hy, hx⟩
          have hz' := (E j).inter u huv.1.2 v huv.2.2 a haj b hbj e e' hne
            ⟨edge i j u huv.1 v huv.2 e ▸ h₁, h₂⟩
          obtain ⟨q, hq, he⟩ := hz'
          have hqj : q ∈ A j := hq.1.elim (fun h => h ▸ huv.1.2) (fun h => h ▸ huv.2.2)
          exact ⟨q, hq, (eqPt j hqj).trans he⟩
        · obtain ⟨w, hw, he⟩ := (E i).inter u hui v hvi x hx.1 y hy.1 e hxy hEq ⟨h₁, hz⟩
          exact atShared (hw.2.elim (fun h => h ▸ hx) (fun h => h ▸ hy)) he
    avoid := by
      intro u hu v hv e w hw h
      obtain ⟨i, hui, hvi⟩ := cover u hu v hv e
      obtain ⟨j, hwj⟩ := mem_iUnion.mp hw
      rw [eqLine i hui hvi e, eqPt j hwj] at h
      exact crossAvoid i j hui hvi hwj e h
  }
  refine ⟨F, ?_, eqPt, fun i u hu v hv e => eqLine i hu hv e⟩
  refine Subset.antisymm ?_ ?_
  · rintro z (⟨u, hu, rfl⟩ | hz)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      change pt u ∈ ⋃ i, (E i).U
      exact mem_iUnion.mpr ⟨i, (eqPt i hi).symm ▸ (E i).pt_mem_U hi⟩
    · simp only [mem_iUnion] at hz
      obtain ⟨u, hu, v, hv, e, hz⟩ := hz
      obtain ⟨i, hi, hi'⟩ := cover u (mem_iUnion.mpr hu) v (mem_iUnion.mpr hv) e
      change z ∈ L u v at hz
      exact mem_iUnion.mpr ⟨i, (E i).line_subset_U hi hi' e (eqLine i hi hi' e ▸ hz)⟩
  · intro z hz
    obtain ⟨i, hz⟩ := mem_iUnion.mp hz
    rcases hz with ⟨u, hu, rfl⟩ | hz
    · rw [← eqPt i hu]
      exact F.pt_mem_U (mem_iUnion.mpr ⟨i, hu⟩)
    · simp only [mem_iUnion] at hz
      obtain ⟨u, hu, v, hv, e, hz⟩ := hz
      apply F.line_subset_U (mem_iUnion.mpr ⟨i, hu⟩) (mem_iUnion.mpr ⟨i, hv⟩) e
      change z ∈ L u v
      rwa [eqLine i hu hv e]

/-- Once the two-rail panel drawings have been placed and agree on their
common rails, they give an embedding of the original section. -/
theorem glue_rail_panels [Finite V] {k : ℕ} (R : SectionRailBoundary G k)
    (next : Fin k → Fin k → Prop) (hasNeighbour : ∀ i, ∃ j, next i j ∨ next j i)
    (noJump : ¬ R.HasJump next)
    (assigned : ∀ C : (G.induce (R.vertices \ R.rails)).ConnectedComponent,
      ∃ i j, next i j ∧ R.OffRailAttaches C i ∧ R.OffRailAttaches C j ∧
        ∀ l, R.OffRailAttaches C l → l = i ∨ l = j) :
    let P := {p : Fin k × Fin k // next p.1 p.2}
    let A (p : P) := railPanel R p.val.1 p.val.2
    ∀ (E : ∀ p, PlaneEmbedding G (A p)),
      (∀ i j, ∀ u ∈ A i ∩ A j, (E i).pt u = (E j).pt u) →
      (∀ i j, ∀ u ∈ A i ∩ A j, ∀ v ∈ A i ∩ A j, G.Adj u v →
        (E i).line u v = (E j).line u v) →
      (∀ i j, (E i).U ∩ (E j).U ⊆ sharedDrawing (B := A j) (E i)) →
      ∃ F : PlaneEmbedding G R.vertices, F.U = ⋃ i, (E i).U ∧
        (∀ i, ∀ u ∈ A i, F.pt u = (E i).pt u) ∧
        ∀ i, ∀ u ∈ A i, ∀ v ∈ A i, G.Adj u v → F.line u v = (E i).line u v := by
  dsimp only
  intro E hpt hline hoverlap
  have hcover := iUnion_railPanel R next hasNeighbour assigned
  rw [← hcover]
  refine glue_panel_embeddings _ E ?_ hpt hline hoverlap
  intro u hu v hv e
  obtain ⟨i, j, hnext, hui, hvi⟩ :=
    edge_mem_railPanel R next hasNeighbour noJump assigned (hcover ▸ hu) (hcover ▸ hv) e
  exact ⟨⟨(i, j), hnext⟩, hui, hvi⟩

end Paper2.ExtBridges
