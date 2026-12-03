import BipartiteContractibility.Shore

/-! Projection of alternating scheme paths onto one shore. -/

namespace BipartiteContractibility

open SimpleGraph Relation

variable {T V : Type*} {H : SimpleGraph T} {G : SimpleGraph V} {r : T ↪ V}

/-- An occurrence of three successive vertices in an oriented walk. -/
private inductive Triple : {u v : V} → G.Walk u v → V → V → V → Prop
  | here {u x y v : V} (e : G.Adj u x) (d : G.Adj x y) (p : G.Walk y v) :
      Triple (.cons e (.cons d p)) u x y
  | later {u v w i x j : V} (e : G.Adj u v) {p : G.Walk v w} :
      Triple p i x j → Triple (.cons e p) i x j

private theorem Triple.adj {s t i x j : V} {p : G.Walk s t}
    (occ : Triple p i x j) : G.Adj i x ∧ G.Adj x j := by
  induction occ with
  | here e d p => exact ⟨e, d⟩
  | later e _ ih => exact ih

private theorem Triple.mem_tail {s t i x j : V} {p : G.Walk s t}
    (occ : Triple p i x j) : x ∈ p.support.tail := by
  induction occ with
  | here e d p => simp
  | later e occ ih =>
    simp only [Walk.support_cons, List.tail_cons]
    exact List.mem_of_mem_tail ih

private theorem Triple.middle_ne_end {s t i x j : V} {p : G.Walk s t}
    (occ : Triple p i x j) (hp : p.IsPath) : x ≠ t := by
  induction occ with
  | here e d w =>
    intro eq
    have h := (Walk.cons_isPath_iff e _).mp hp
    have hx := (Walk.cons_isPath_iff d _).mp h.1
    exact hx.2 (eq.symm ▸ w.end_mem_support)
  | later e occ ih =>
    exact ih ((Walk.cons_isPath_iff e _).mp hp).1

private theorem Triple.unique {s t i x j i' j' : V} {p : G.Walk s t}
    (first : Triple p i x j) (second : Triple p i' x j') (hp : p.IsPath) :
    i = i' ∧ j = j' := by
  induction first with
  | here e d w =>
    cases second with
    | here => exact ⟨rfl, rfl⟩
    | later _ occ =>
      have hx := (Walk.cons_isPath_iff d _).mp ((Walk.cons_isPath_iff e _).mp hp).1
      exact False.elim (hx.2 occ.mem_tail)
  | later e occ ih =>
    cases second with
    | here e' d w =>
      have hx := (Walk.cons_isPath_iff d _).mp ((Walk.cons_isPath_iff e' _).mp hp).1
      exact False.elim (hx.2 occ.mem_tail)
    | later _ next => exact ih next ((Walk.cons_isPath_iff e _).mp hp).1

/-- Read a two-coloured walk as a chain on its initial colour, projecting the
consecutive pairs of edges and leaving its last edge to the opposite root. -/
private theorem project_walk (c : EndpointColouring H G r) {a b : T} (hab : a ≠ b)
    {u v : V} (p : G.Walk u v) (hu : c.colour u = a) (hv : c.colour v = b)
    (colours : ∀ z ∈ p.support, c.colour z = a ∨ c.colour z = b)
    (step : ColourClass c a → ColourClass c a → Prop)
    (use_triple : ∀ {i j : ColourClass c a} {x : V}, Triple p i.val x j.val →
      c.colour x = b → step i j) :
    ∃ j : ColourClass c a, ReflTransGen step ⟨u, hu⟩ j ∧ G.Adj j.val v ∧
      ∀ k : ColourClass c a, k.val ∈ p.support → ReflTransGen step ⟨u, hu⟩ k := by
  cases p with
  | nil => exact False.elim (hab (hu.symm.trans hv))
  | @cons u x v e p =>
    have hx : c.colour x = b := by
      apply (colours x (by simp [p.start_mem_support])).resolve_left
      intro eq
      exact c.proper e (hu.trans eq.symm)
    cases p with
    | nil =>
      refine ⟨⟨u, hu⟩, .refl, e, ?_⟩
      intro k hk
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        at hk
      rcases hk with h | h
      · have heq : k = ⟨u, hu⟩ := Subtype.ext h
        subst k
        exact .refl
      · exact False.elim (hab (k.property.symm.trans ((congrArg c.colour h).trans hv)))
    | @cons x w v d p =>
      have hw : c.colour w = a := by
        apply (colours w (by simp [p.start_mem_support])).resolve_right
        intro eq
        exact c.proper d (hx.trans eq.symm)
      have he : step ⟨u, hu⟩ ⟨w, hw⟩ := use_triple (Triple.here e d p) hx
      obtain ⟨j, tail, last, visit⟩ := project_walk c hab p hw hv
        (fun z hz => colours z (by simp [hz])) step
        (fun occ h => use_triple (Triple.later e (Triple.later d occ)) h)
      refine ⟨j, (ReflTransGen.single he).trans tail, last, ?_⟩
      intro k hk
      simp only [Walk.support_cons, List.mem_cons] at hk
      rcases hk with h | h | h
      · have heq : k = ⟨u, hu⟩ := Subtype.ext h
        subst k
        exact .refl
      · exact False.elim (hab (k.property.symm.trans ((congrArg c.colour h).trans hx)))
      · exact (ReflTransGen.single he).trans (visit k h)
termination_by p.length

private noncomputable def EndpointColouring.projectionWithCoverage (c : EndpointColouring H G r)
    (side : T → Bool) (cross : Bipartition H side) :
    {P : Projection c side // ∀ (a : LeftShore side) (b : RightShore side)
      (h : H.Adj a.val b.val) (i : ColourClass c a.val),
      i.val ∈ (c.scheme.path h).support →
        (P.graph a).Reach Set.univ (colourRoot c a.val) i} := by
  classical
  let scheme := c.scheme
  let Occurs (a : LeftShore side) (x : Labels c side)
      (ij : ColourClass c a.val × ColourClass c a.val) :=
    ∃ h : H.Adj a.val (c.colour x.val), Triple (scheme.path h) ij.1.val x.val ij.2.val
  let graph (a : LeftShore side) : LabelledGraph (Labels c side) (ColourClass c a.val) :=
    ⟨fun x => if h : ∃ ij, Occurs a x ij then some (Classical.choose h) else none⟩
  have choose_pair {a : LeftShore side} {x : Labels c side}
      {ij : ColourClass c a.val × ColourClass c a.val}
      (occ : Occurs a x ij) : (graph a).ends x = some ij := by
    have hex : ∃ pair, Occurs a x pair := ⟨ij, occ⟩
    simp only [graph, dif_pos hex, Option.some.injEq]
    obtain ⟨h, obtained⟩ := Classical.choose_spec hex
    obtain ⟨_, wanted⟩ := occ
    have unique := obtained.unique wanted (scheme.isPath h)
    exact Prod.ext (Subtype.ext unique.1) (Subtype.ext unique.2)
  let chainEdge (a : LeftShore side) (b : RightShore side) (i j : ColourClass c a.val) :=
    ∃ x : Labels c side, (graph a).ends x = some (i, j) ∧ c.colour x.val = b.val
  have path_chain (a : LeftShore side) (b : RightShore side) (hab : H.Adj a.val b.val) :
      ∃ j : ColourClass c a.val,
        ReflTransGen (chainEdge a b) (colourRoot c a.val) j ∧ G.Adj j.val (r b.val) ∧
        ∀ i : ColourClass c a.val, i.val ∈ (scheme.path hab).support →
          ReflTransGen (chainEdge a b) (colourRoot c a.val) i := by
    let p := scheme.path hab
    have colours (v : V) (hv : v ∈ p.support) : c.colour v = a.val ∨ c.colour v = b.val :=
      (c.joins hab).choose_spec v (Walk.support_toPath_subset _ hv)
    have use {i j : ColourClass c a.val} {v : V} (h : Triple p i.val v j.val)
        (hv : c.colour v = b.val) : chainEdge a b i j := by
      have hnonroot : v ∉ Set.range r := by
        rintro ⟨k, hk⟩
        have hvp := List.mem_of_mem_tail h.mem_tail
        rcases scheme.root_ends hab (hk.symm ▸ hvp) with hka | hkb
        · exact hab.ne (hka.symm.trans ((c.root_colour k).symm.trans
            ((congrArg c.colour hk).trans hv)))
        · exact h.middle_ne_end (scheme.isPath hab) (hk.symm.trans (congrArg r hkb))
      let x : Labels c side := ⟨v, by rw [hv]; exact b.property, hnonroot⟩
      have occ : Occurs a x (i, j) := by
        change ∃ h' : H.Adj a.val (c.colour v), Triple (scheme.path h') i.val v j.val
        rw [hv]
        exact ⟨hab, h⟩
      exact ⟨x, choose_pair occ, hv⟩
    exact project_walk c (fun eq => cross hab (congrArg side eq)) p
      (c.root_colour a.val) (c.root_colour b.val) colours (chainEdge a b) use
  refine ⟨⟨graph, ?_, ?_⟩, ?_⟩
  · intro a x i j he
    by_cases h : ∃ ij, Occurs a x ij
    · simp only [graph, dif_pos h, Option.some.injEq] at he
      have occ : Occurs a x (i, j) := he ▸ Classical.choose_spec h
      obtain ⟨_, triple⟩ := occ
      exact triple.adj
    · simp [graph, h] at he
  · intro a b hab
    obtain ⟨j, reach, last, _⟩ := path_chain a b hab
    exact ⟨j, reach, last⟩
  · intro a b hab i hi
    have reach := (path_chain a b hab).choose_spec.2.2 i hi
    clear hi
    induction reach with
    | refl => exact .refl _
    | tail _ step ih =>
      obtain ⟨x, edge, _⟩ := step
      exact .trans _ _ _ ih (.rel _ _ ⟨x, Set.mem_univ x, Or.inl edge⟩)

/-- Each right-shore nonroot labels the two edges it straddles in at most one
path from a fixed left root. Simple paths make its two neighbours unique. -/
noncomputable def EndpointColouring.projection (c : EndpointColouring H G r)
    (side : T → Bool) (cross : Bipartition H side) : Projection c side :=
  (c.projectionWithCoverage side cross).val

/-- Every left colour class is covered by its root and the prescribed paths
from that root to the right shore. -/
def EndpointColouring.CoveredOnShore (c : EndpointColouring H G r) (side : T → Bool) : Prop :=
  ∀ (a : LeftShore side) (i : ColourClass c a.val), i = colourRoot c a.val ∨
    ∃ (b : RightShore side) (h : H.Adj a.val b.val), i.val ∈ (c.scheme.path h).support

/-- If a left colour class is covered by its projected paths and root, those
paths connect its entire projection. An isolated root satisfies the same
argument by reflexivity. -/
theorem EndpointColouring.projection_connected (c : EndpointColouring H G r)
    {side : T → Bool} (cross : Bipartition H side) (covers : c.CoveredOnShore side)
    (a : LeftShore side) (i j : ColourClass c a.val) :
    ((c.projection side cross).graph a).Reach Set.univ i j := by
  have reachRoot (k : ColourClass c a.val) :
      ((c.projection side cross).graph a).Reach Set.univ (colourRoot c a.val) k := by
    rcases covers a k with h | ⟨b, e, hk⟩
    · subst k
      exact .refl _
    · exact (c.projectionWithCoverage side cross).property a b e k hk
  exact .trans _ _ _ (.symm _ _ (reachRoot i)) (reachRoot j)

end BipartiteContractibility
